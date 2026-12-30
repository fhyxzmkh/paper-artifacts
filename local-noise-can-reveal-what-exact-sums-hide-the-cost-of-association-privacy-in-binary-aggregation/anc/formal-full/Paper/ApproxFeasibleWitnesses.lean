import Paper.ApproxFeasibleProduct
import Paper.ApproxFeasibleRows256
import Paper.ApproxFeasibleRows512
import Paper.ApproxFeasibleRows1024

set_option autoImplicit false

namespace Paper

theorem table2ApproxProduct_256_4_65536 :
    Table2ApproxProductCertificate 65536 256 4 (2760798668/137438953472) :=
  table2ApproxProduct_of_curve (by decide) (by decide) (by norm_num) (by norm_num)
    privacyCurve_feasible_256_4

theorem table2ApproxProduct_512_4_262144 :
    Table2ApproxProductCertificate 262144 512 4 (1940174664/137438953472) :=
  table2ApproxProduct_of_curve (by decide) (by decide) (by norm_num) (by norm_num)
    privacyCurve_feasible_512_4

theorem table2ApproxProduct_1024_4_1048576 :
    Table2ApproxProductCertificate 1048576 1024 4 (1367276415/137438953472) :=
  table2ApproxProduct_of_curve (by decide) (by decide) (by norm_num) (by norm_num)
    privacyCurve_feasible_1024_4

theorem table2ApproxProduct_256_1_1048576 :
    Table2ApproxProductCertificate 1048576 256 1 (739705029/137438953472) :=
  table2ApproxProduct_of_curve (by decide) (by decide) (by norm_num) (by norm_num)
    privacyCurve_feasible_256_1

theorem table2ApproxProduct_256_2_1048576 :
    Table2ApproxProductCertificate 1048576 256 2 (1436413123/137438953472) :=
  table2ApproxProduct_of_curve (by decide) (by decide) (by norm_num) (by norm_num)
    privacyCurve_feasible_256_2

theorem table2ApproxProduct_256_4_1048576 :
    Table2ApproxProductCertificate 1048576 256 4 (2760798668/137438953472) :=
  table2ApproxProduct_of_curve (by decide) (by decide) (by norm_num) (by norm_num)
    privacyCurve_feasible_256_4

end Paper
