! The pinned wheel hides its error hook. Use this isolated benchmark-only stub;
! valid fixtures and public API paths never call it.
subroutine scipy_xerbla(srname,info)
 implicit none
 character(*) srname
 integer info
 print *, 'Unexpected invalid LAPACK input: ',srname,info
 error stop 1
end subroutine
