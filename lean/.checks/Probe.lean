module
import LiebMasterReductionLean.LowProjection
open Equiv Matrix Lieb
open scoped ComplexOrder Classical
#check Finset.sum_toList
#check Finset.sum_toList_map
#check Finset.sum_map_toList
#check List.sum_toFinset
#check List.sum_map_add
#check List.sum_map_mul_left
#check List.sum_map_mul_right
#check List.sum_map_insert
#check List.sum_map_eq_zero
#check Finset.sum_filter
#check Finset.sum_subset
#check Fintype.sum_prod_type
#check Finset.erase_right_comm
#check Finset.erase_comm
#check Finset.erase_erase
#check Finset.erase_idem
#check Finset.erase_eq_of_notMem
#check Finset.sdiff_sdiff
#check Finset.sdiff_union
#check Finset.sum_ite_mem
#check Finset.sum_filter_add_sum_filter_not
#check Finset.sum_congr
#check is_const_of_deriv_eq_zero
#check is_const_of_deriv_eq_zero'
#check is_const_of_deriv_eq_zero
#check HasDerivAt.add_const
