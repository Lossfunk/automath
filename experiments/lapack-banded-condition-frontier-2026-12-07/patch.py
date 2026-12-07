import sys
from pathlib import Path

p=Path(sys.argv[1] if len(sys.argv)>1 else "dlatbs.f")
s=p.read_text()
def once(old,new):
    global s
    assert s.count(old)==1,old
    s=s.replace(old,new,1)

once("\n     $                   SCALE, CNORM, INFO )\n",
     "\n     $                   SCALE, CNORM, INFO )\n"
     "      USE, INTRINSIC :: IEEE_ARITHMETIC, ONLY: IEEE_IS_FINITE,\n"
     "     $     IEEE_ROUND_TYPE, IEEE_GET_ROUNDING_MODE, IEEE_NEAREST,\n"
     "     $     OPERATOR(==)\n")
once("      LOGICAL            NOTRAN, NOUNIT, UPPER","""      LOGICAL            NOTRAN, NOUNIT, UPPER, FINITE_DIAG
      INTEGER            IA, IFAR, ISTAT
      INTEGER, ALLOCATABLE :: FARMAX( : )
      TYPE( IEEE_ROUND_TYPE ) ROUNDMODE""")
once("""*           Solve A * x = b
*
            DO 110 J = JFIRST, JLAST, JINC""","""*           Solve A * x = b.
*
*           Only the next KD unsolved entries can have received a
*           local update. Outside this frontier an index maximizing
*           the initial absolute RHS stays a maximizer under a
*           uniform nonnegative scale (including rounded ties).
*           A singular reset makes all remaining entries zero.
*
            IF( N.GE.32 .AND. KD.LE.N/8 ) THEN
               CALL IEEE_GET_ROUNDING_MODE( ROUNDMODE )
               FINITE_DIAG = .TRUE.
*              For DIAG = 'U' the diagonal is implied and its
*              stored locations need not contain initialized data.
               IF( NOUNIT ) THEN
                  FINITE_DIAG = ALL(
     $               IEEE_IS_FINITE( AB( MAIND, 1:N ) ) )
               END IF
               IF( ROUNDMODE.EQ.IEEE_NEAREST .AND. FINITE_DIAG .AND.
     $             ALL( IEEE_IS_FINITE( X( 1:N ) ) ) .AND.
     $             ALL( IEEE_IS_FINITE( CNORM( 1:N ) ) ) ) THEN
                  ALLOCATE( FARMAX( N ), STAT=ISTAT )
                  IF( ISTAT.EQ.0 ) THEN
                     IA = JLAST
                     DO I = JLAST, JFIRST, -JINC
                        IF( ABS( X( I ) ).GT.ABS( X( IA ) ) )
     $                     IA = I
                        FARMAX( I ) = IA
                     END DO
                  END IF
               END IF
            END IF
            DO 110 J = JFIRST, JLAST, JINC""")

once("""                     I = IDAMAX( J-1, X, 1 )
                     XMAX = ABS( X( I ) )""","""                     IF( ALLOCATED( FARMAX ) .AND. ALL(
     $                   IEEE_IS_FINITE( X( J-JLEN:J-1 ) ) ) ) THEN
                        XMAX = ZERO
                        IFAR = J-JLEN-1
                        IF( IFAR.GE.1 ) XMAX = ABS( X( FARMAX(
     $                                                   IFAR ) ) )
                        DO I = J-JLEN, J-1
                           XMAX = MAX( XMAX, ABS( X( I ) ) )
                        END DO
                     ELSE
                        I = IDAMAX( J-1, X, 1 )
                        XMAX = ABS( X( I ) )
                     END IF""")

once("""                  I = J + IDAMAX( N-J, X( J+1 ), 1 )
                  XMAX = ABS( X( I ) )""","""                  IF( ALLOCATED( FARMAX ) .AND. ALL(
     $                IEEE_IS_FINITE( X( J+1:J+JLEN ) ) ) ) THEN
                     XMAX = ZERO
                     IF( J+JLEN.LT.N ) THEN
                        IFAR = J+JLEN+1
                        XMAX = ABS( X( FARMAX( IFAR ) ) )
                     END IF
                     DO I = J+1, J+JLEN
                        XMAX = MAX( XMAX, ABS( X( I ) ) )
                     END DO
                  ELSE
                     I = J + IDAMAX( N-J, X( J+1 ), 1 )
                     XMAX = ABS( X( I ) )
                  END IF""")
Path(sys.argv[2] if len(sys.argv)>2 else "dlatbs-patched.f").write_text(s)
