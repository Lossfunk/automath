program branch_check
 use, intrinsic :: ieee_arithmetic
 implicit none
 integer, parameter :: n=64, kd=1
 double precision :: x(n), y(n), ab(2,n), z(n), scale, big, poison
 integer :: i, orientation, implied, info, hit, bad
 character :: uplo,diag
 common /front_counts/ hit,bad
 big=4294967296d0
 call ieee_set_halting_mode(ieee_invalid,.false.)
 poison=ieee_value(1d0,ieee_signaling_nan)
 call ieee_set_flag(ieee_invalid,.false.)
 call ieee_set_halting_mode(ieee_invalid,.true.)
 do orientation=1,2
   do implied=0,1
     do i=1,n
       x(i)=1d0+mod(i-1,7)
     enddo
     y=x
     if (implied.eq.0) then
       diag='N'
     else
       diag='U'
     endif
     if (orientation.eq.1) then
       uplo='U'
       ab(1,:)=big
       if(implied.eq.0) then
         ab(2,:)=1d0
       else
         ab(2,:)=poison
       endif
       y(1:n-1)=y(1:n-1)+big*x(2:n)
     else
       uplo='L'
       ab(2,:)=big
       if(implied.eq.0) then
         ab(1,:)=1d0
       else
         ab(1,:)=poison
       endif
       y(2:n)=y(2:n)+big*x(1:n-1)
     endif
     hit=0
     bad=0
     call scipy_dlatbs(uplo,'N',diag,'N',n,kd,ab,2,y,scale,z,info)
     if (any(x.ne.y).or.scale.ne.1d0.or.info.ne.0.or.hit.ne.63.or.bad.ne.0) then
       print *, uplo,diag,hit,bad,scale,info
       stop 1
     endif
     print '(A,1X,A,1X,A,I0,A,I0)',uplo,diag,'cache updates=',hit,', maximum mismatches=',bad
   enddo
 enddo
end program branch_check
