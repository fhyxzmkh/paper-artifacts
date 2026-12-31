import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows05376_05408 : List CellEndpoint := [
  ⟨3601333,3877742⟩,
  ⟨3601236,3877652⟩,
  ⟨3601139,3877561⟩,
  ⟨3601042,3877471⟩,
  ⟨3600946,3877380⟩,
  ⟨3600849,3877290⟩,
  ⟨3600752,3877200⟩,
  ⟨3600655,3877109⟩,
  ⟨3600558,3877019⟩,
  ⟨3600462,3876928⟩,
  ⟨3600365,3876838⟩,
  ⟨3600268,3876747⟩,
  ⟨3600172,3876657⟩,
  ⟨3600075,3876567⟩,
  ⟨3599978,3876476⟩,
  ⟨3599882,3876386⟩,
  ⟨3599785,3876296⟩,
  ⟨3599688,3876206⟩,
  ⟨3599592,3876115⟩,
  ⟨3599495,3876025⟩,
  ⟨3599399,3875935⟩,
  ⟨3599302,3875845⟩,
  ⟨3599206,3875754⟩,
  ⟨3599109,3875664⟩,
  ⟨3599013,3875574⟩,
  ⟨3598916,3875484⟩,
  ⟨3598820,3875394⟩,
  ⟨3598723,3875303⟩,
  ⟨3598627,3875213⟩,
  ⟨3598530,3875123⟩,
  ⟨3598434,3875033⟩,
  ⟨3598338,3874943⟩
]

theorem screenExample100000Block05376_05408 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05376 screenExample100000Boundary05408 screenExample100000Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5376 screenExample100000Rows05376_05408 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05408_05440 : List CellEndpoint := [
  ⟨3598241,3874853⟩,
  ⟨3598145,3874763⟩,
  ⟨3598048,3874673⟩,
  ⟨3597952,3874583⟩,
  ⟨3597856,3874493⟩,
  ⟨3597760,3874403⟩,
  ⟨3597663,3874313⟩,
  ⟨3597567,3874223⟩,
  ⟨3597471,3874133⟩,
  ⟨3597374,3874043⟩,
  ⟨3597278,3873953⟩,
  ⟨3597182,3873863⟩,
  ⟨3597086,3873773⟩,
  ⟨3596990,3873683⟩,
  ⟨3596894,3873594⟩,
  ⟨3596797,3873504⟩,
  ⟨3596701,3873414⟩,
  ⟨3596605,3873324⟩,
  ⟨3596509,3873234⟩,
  ⟨3596413,3873145⟩,
  ⟨3596317,3873055⟩,
  ⟨3596221,3872965⟩,
  ⟨3596125,3872875⟩,
  ⟨3596029,3872786⟩,
  ⟨3595933,3872696⟩,
  ⟨3595837,3872606⟩,
  ⟨3595741,3872516⟩,
  ⟨3595645,3872427⟩,
  ⟨3595549,3872337⟩,
  ⟨3595453,3872247⟩,
  ⟨3595357,3872158⟩,
  ⟨3595261,3872068⟩
]

theorem screenExample100000Block05408_05440 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05408 screenExample100000Boundary05440 screenExample100000Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5408 screenExample100000Rows05408_05440 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05440_05472 : List CellEndpoint := [
  ⟨3595165,3871979⟩,
  ⟨3595069,3871889⟩,
  ⟨3594974,3871799⟩,
  ⟨3594878,3871710⟩,
  ⟨3594782,3871620⟩,
  ⟨3594686,3871531⟩,
  ⟨3594590,3871441⟩,
  ⟨3594494,3871352⟩,
  ⟨3594399,3871262⟩,
  ⟨3594303,3871173⟩,
  ⟨3594207,3871083⟩,
  ⟨3594112,3870994⟩,
  ⟨3594016,3870905⟩,
  ⟨3593920,3870815⟩,
  ⟨3593824,3870726⟩,
  ⟨3593729,3870636⟩,
  ⟨3593633,3870547⟩,
  ⟨3593538,3870458⟩,
  ⟨3593442,3870368⟩,
  ⟨3593346,3870279⟩,
  ⟨3593251,3870190⟩,
  ⟨3593155,3870100⟩,
  ⟨3593060,3870011⟩,
  ⟨3592964,3869922⟩,
  ⟨3592869,3869833⟩,
  ⟨3592773,3869743⟩,
  ⟨3592678,3869654⟩,
  ⟨3592582,3869565⟩,
  ⟨3592487,3869476⟩,
  ⟨3592391,3869387⟩,
  ⟨3592296,3869298⟩,
  ⟨3592200,3869208⟩
]

theorem screenExample100000Block05440_05472 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05440 screenExample100000Boundary05472 screenExample100000Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5440 screenExample100000Rows05440_05472 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05472_05504 : List CellEndpoint := [
  ⟨3592105,3869119⟩,
  ⟨3592009,3869030⟩,
  ⟨3591914,3868941⟩,
  ⟨3591819,3868852⟩,
  ⟨3591723,3868763⟩,
  ⟨3591628,3868674⟩,
  ⟨3591533,3868585⟩,
  ⟨3591437,3868496⟩,
  ⟨3591342,3868407⟩,
  ⟨3591247,3868318⟩,
  ⟨3591152,3868229⟩,
  ⟨3591056,3868140⟩,
  ⟨3590961,3868051⟩,
  ⟨3590866,3867962⟩,
  ⟨3590771,3867873⟩,
  ⟨3590676,3867784⟩,
  ⟨3590580,3867695⟩,
  ⟨3590485,3867606⟩,
  ⟨3590390,3867517⟩,
  ⟨3590295,3867428⟩,
  ⟨3590200,3867340⟩,
  ⟨3590105,3867251⟩,
  ⟨3590010,3867162⟩,
  ⟨3589915,3867073⟩,
  ⟨3589820,3866984⟩,
  ⟨3589725,3866896⟩,
  ⟨3589630,3866807⟩,
  ⟨3589535,3866718⟩,
  ⟨3589440,3866629⟩,
  ⟨3589345,3866541⟩,
  ⟨3589250,3866452⟩,
  ⟨3589155,3866363⟩
]

theorem screenExample100000Block05472_05504 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05472 screenExample100000Boundary05504 screenExample100000Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5472 screenExample100000Rows05472_05504 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05504_05536 : List CellEndpoint := [
  ⟨3589060,3866275⟩,
  ⟨3588965,3866186⟩,
  ⟨3588870,3866097⟩,
  ⟨3588775,3866009⟩,
  ⟨3588680,3865920⟩,
  ⟨3588585,3865831⟩,
  ⟨3588490,3865743⟩,
  ⟨3588396,3865654⟩,
  ⟨3588301,3865566⟩,
  ⟨3588206,3865477⟩,
  ⟨3588111,3865389⟩,
  ⟨3588017,3865300⟩,
  ⟨3587922,3865212⟩,
  ⟨3587827,3865123⟩,
  ⟨3587732,3865035⟩,
  ⟨3587638,3864946⟩,
  ⟨3587543,3864858⟩,
  ⟨3587448,3864769⟩,
  ⟨3587354,3864681⟩,
  ⟨3587259,3864593⟩,
  ⟨3587164,3864504⟩,
  ⟨3587070,3864416⟩,
  ⟨3586975,3864327⟩,
  ⟨3586880,3864239⟩,
  ⟨3586786,3864151⟩,
  ⟨3586691,3864062⟩,
  ⟨3586597,3863974⟩,
  ⟨3586502,3863886⟩,
  ⟨3586408,3863798⟩,
  ⟨3586313,3863709⟩,
  ⟨3586219,3863621⟩,
  ⟨3586124,3863533⟩
]

theorem screenExample100000Block05504_05536 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05504 screenExample100000Boundary05536 screenExample100000Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5504 screenExample100000Rows05504_05536 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05536_05568 : List CellEndpoint := [
  ⟨3586030,3863445⟩,
  ⟨3585935,3863356⟩,
  ⟨3585841,3863268⟩,
  ⟨3585747,3863180⟩,
  ⟨3585652,3863092⟩,
  ⟨3585558,3863004⟩,
  ⟨3585463,3862916⟩,
  ⟨3585369,3862828⟩,
  ⟨3585275,3862739⟩,
  ⟨3585180,3862651⟩,
  ⟨3585086,3862563⟩,
  ⟨3584992,3862475⟩,
  ⟨3584898,3862387⟩,
  ⟨3584803,3862299⟩,
  ⟨3584709,3862211⟩,
  ⟨3584615,3862123⟩,
  ⟨3584521,3862035⟩,
  ⟨3584426,3861947⟩,
  ⟨3584332,3861859⟩,
  ⟨3584238,3861771⟩,
  ⟨3584144,3861683⟩,
  ⟨3584050,3861595⟩,
  ⟨3583956,3861507⟩,
  ⟨3583861,3861420⟩,
  ⟨3583767,3861332⟩,
  ⟨3583673,3861244⟩,
  ⟨3583579,3861156⟩,
  ⟨3583485,3861068⟩,
  ⟨3583391,3860980⟩,
  ⟨3583297,3860892⟩,
  ⟨3583203,3860805⟩,
  ⟨3583109,3860717⟩
]

theorem screenExample100000Block05536_05568 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05536 screenExample100000Boundary05568 screenExample100000Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5536 screenExample100000Rows05536_05568 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05568_05600 : List CellEndpoint := [
  ⟨3583015,3860629⟩,
  ⟨3582921,3860541⟩,
  ⟨3582827,3860454⟩,
  ⟨3582733,3860366⟩,
  ⟨3582639,3860278⟩,
  ⟨3582545,3860191⟩,
  ⟨3582451,3860103⟩,
  ⟨3582358,3860015⟩,
  ⟨3582264,3859928⟩,
  ⟨3582170,3859840⟩,
  ⟨3582076,3859752⟩,
  ⟨3581982,3859665⟩,
  ⟨3581888,3859577⟩,
  ⟨3581794,3859489⟩,
  ⟨3581701,3859402⟩,
  ⟨3581607,3859314⟩,
  ⟨3581513,3859227⟩,
  ⟨3581419,3859139⟩,
  ⟨3581326,3859052⟩,
  ⟨3581232,3858964⟩,
  ⟨3581138,3858877⟩,
  ⟨3581045,3858789⟩,
  ⟨3580951,3858702⟩,
  ⟨3580857,3858614⟩,
  ⟨3580764,3858527⟩,
  ⟨3580670,3858440⟩,
  ⟨3580576,3858352⟩,
  ⟨3580483,3858265⟩,
  ⟨3580389,3858177⟩,
  ⟨3580296,3858090⟩,
  ⟨3580202,3858003⟩,
  ⟨3580108,3857915⟩
]

theorem screenExample100000Block05568_05600 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05568 screenExample100000Boundary05600 screenExample100000Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5568 screenExample100000Rows05568_05600 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05600_05632 : List CellEndpoint := [
  ⟨3580015,3857828⟩,
  ⟨3579921,3857741⟩,
  ⟨3579828,3857653⟩,
  ⟨3579734,3857566⟩,
  ⟨3579641,3857479⟩,
  ⟨3579547,3857392⟩,
  ⟨3579454,3857304⟩,
  ⟨3579361,3857217⟩,
  ⟨3579267,3857130⟩,
  ⟨3579174,3857043⟩,
  ⟨3579080,3856955⟩,
  ⟨3578987,3856868⟩,
  ⟨3578894,3856781⟩,
  ⟨3578800,3856694⟩,
  ⟨3578707,3856607⟩,
  ⟨3578614,3856520⟩,
  ⟨3578520,3856433⟩,
  ⟨3578427,3856346⟩,
  ⟨3578334,3856259⟩,
  ⟨3578241,3856171⟩,
  ⟨3578147,3856084⟩,
  ⟨3578054,3855997⟩,
  ⟨3577961,3855910⟩,
  ⟨3577868,3855823⟩,
  ⟨3577774,3855736⟩,
  ⟨3577681,3855649⟩,
  ⟨3577588,3855562⟩,
  ⟨3577495,3855475⟩,
  ⟨3577402,3855389⟩,
  ⟨3577309,3855302⟩,
  ⟨3577216,3855215⟩,
  ⟨3577123,3855128⟩
]

theorem screenExample100000Block05600_05632 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05600 screenExample100000Boundary05632 screenExample100000Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5600 screenExample100000Rows05600_05632 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05376_05440 : List CellEndpoint := screenExample100000Rows05376_05408++screenExample100000Rows05408_05440
theorem screenExample100000Block05376_05440 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05376 screenExample100000Boundary05440 screenExample100000Rows05376_05440 :=
  screenExample100000Block05376_05408.append screenExample100000Block05408_05440

def screenExample100000Rows05440_05504 : List CellEndpoint := screenExample100000Rows05440_05472++screenExample100000Rows05472_05504
theorem screenExample100000Block05440_05504 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05440 screenExample100000Boundary05504 screenExample100000Rows05440_05504 :=
  screenExample100000Block05440_05472.append screenExample100000Block05472_05504

def screenExample100000Rows05376_05504 : List CellEndpoint := screenExample100000Rows05376_05440++screenExample100000Rows05440_05504
theorem screenExample100000Block05376_05504 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05376 screenExample100000Boundary05504 screenExample100000Rows05376_05504 :=
  screenExample100000Block05376_05440.append screenExample100000Block05440_05504

def screenExample100000Rows05504_05568 : List CellEndpoint := screenExample100000Rows05504_05536++screenExample100000Rows05536_05568
theorem screenExample100000Block05504_05568 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05504 screenExample100000Boundary05568 screenExample100000Rows05504_05568 :=
  screenExample100000Block05504_05536.append screenExample100000Block05536_05568

def screenExample100000Rows05568_05632 : List CellEndpoint := screenExample100000Rows05568_05600++screenExample100000Rows05600_05632
theorem screenExample100000Block05568_05632 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05568 screenExample100000Boundary05632 screenExample100000Rows05568_05632 :=
  screenExample100000Block05568_05600.append screenExample100000Block05600_05632

def screenExample100000Rows05504_05632 : List CellEndpoint := screenExample100000Rows05504_05568++screenExample100000Rows05568_05632
theorem screenExample100000Block05504_05632 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05504 screenExample100000Boundary05632 screenExample100000Rows05504_05632 :=
  screenExample100000Block05504_05568.append screenExample100000Block05568_05632

def screenExample100000Rows05376_05632 : List CellEndpoint := screenExample100000Rows05376_05504++screenExample100000Rows05504_05632
theorem screenExample100000Block05376_05632 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05376 screenExample100000Boundary05632 screenExample100000Rows05376_05632 :=
  screenExample100000Block05376_05504.append screenExample100000Block05504_05632

end V8.RealModel.ScreenGrid
