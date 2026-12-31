import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows13312_13344 : List CellEndpoint := [
  ⟨3610796,3890911⟩,
  ⟨3610756,3890874⟩,
  ⟨3610716,3890838⟩,
  ⟨3610676,3890801⟩,
  ⟨3610635,3890765⟩,
  ⟨3610595,3890728⟩,
  ⟨3610555,3890692⟩,
  ⟨3610514,3890656⟩,
  ⟨3610474,3890619⟩,
  ⟨3610434,3890583⟩,
  ⟨3610393,3890546⟩,
  ⟨3610353,3890510⟩,
  ⟨3610313,3890473⟩,
  ⟨3610273,3890437⟩,
  ⟨3610232,3890401⟩,
  ⟨3610192,3890364⟩,
  ⟨3610152,3890328⟩,
  ⟨3610111,3890291⟩,
  ⟨3610071,3890255⟩,
  ⟨3610031,3890219⟩,
  ⟨3609991,3890182⟩,
  ⟨3609950,3890146⟩,
  ⟨3609910,3890109⟩,
  ⟨3609870,3890073⟩,
  ⟨3609830,3890037⟩,
  ⟨3609789,3890000⟩,
  ⟨3609749,3889964⟩,
  ⟨3609709,3889927⟩,
  ⟨3609668,3889891⟩,
  ⟨3609628,3889855⟩,
  ⟨3609588,3889818⟩,
  ⟨3609548,3889782⟩
]

theorem screenB585100Block13312_13344 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13312 screenB585100Boundary13344 screenB585100Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13312 screenB585100Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13344_13376 : List CellEndpoint := [
  ⟨3609508,3889745⟩,
  ⟨3609467,3889709⟩,
  ⟨3609427,3889673⟩,
  ⟨3609387,3889636⟩,
  ⟨3609347,3889600⟩,
  ⟨3609306,3889564⟩,
  ⟨3609266,3889527⟩,
  ⟨3609226,3889491⟩,
  ⟨3609186,3889455⟩,
  ⟨3609145,3889418⟩,
  ⟨3609105,3889382⟩,
  ⟨3609065,3889345⟩,
  ⟨3609025,3889309⟩,
  ⟨3608985,3889273⟩,
  ⟨3608944,3889236⟩,
  ⟨3608904,3889200⟩,
  ⟨3608864,3889164⟩,
  ⟨3608824,3889127⟩,
  ⟨3608784,3889091⟩,
  ⟨3608743,3889055⟩,
  ⟨3608703,3889018⟩,
  ⟨3608663,3888982⟩,
  ⟨3608623,3888946⟩,
  ⟨3608583,3888909⟩,
  ⟨3608542,3888873⟩,
  ⟨3608502,3888837⟩,
  ⟨3608462,3888801⟩,
  ⟨3608422,3888764⟩,
  ⟨3608382,3888728⟩,
  ⟨3608342,3888692⟩,
  ⟨3608301,3888655⟩,
  ⟨3608261,3888619⟩
]

theorem screenB585100Block13344_13376 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13344 screenB585100Boundary13376 screenB585100Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13344 screenB585100Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13376_13408 : List CellEndpoint := [
  ⟨3608221,3888583⟩,
  ⟨3608181,3888546⟩,
  ⟨3608141,3888510⟩,
  ⟨3608101,3888474⟩,
  ⟨3608060,3888438⟩,
  ⟨3608020,3888401⟩,
  ⟨3607980,3888365⟩,
  ⟨3607940,3888329⟩,
  ⟨3607900,3888292⟩,
  ⟨3607860,3888256⟩,
  ⟨3607820,3888220⟩,
  ⟨3607779,3888184⟩,
  ⟨3607739,3888147⟩,
  ⟨3607699,3888111⟩,
  ⟨3607659,3888075⟩,
  ⟨3607619,3888039⟩,
  ⟨3607579,3888002⟩,
  ⟨3607539,3887966⟩,
  ⟨3607499,3887930⟩,
  ⟨3607458,3887894⟩,
  ⟨3607418,3887857⟩,
  ⟨3607378,3887821⟩,
  ⟨3607338,3887785⟩,
  ⟨3607298,3887749⟩,
  ⟨3607258,3887712⟩,
  ⟨3607218,3887676⟩,
  ⟨3607178,3887640⟩,
  ⟨3607138,3887604⟩,
  ⟨3607098,3887567⟩,
  ⟨3607057,3887531⟩,
  ⟨3607017,3887495⟩,
  ⟨3606977,3887459⟩
]

theorem screenB585100Block13376_13408 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13376 screenB585100Boundary13408 screenB585100Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13376 screenB585100Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13408_13440 : List CellEndpoint := [
  ⟨3606937,3887422⟩,
  ⟨3606897,3887386⟩,
  ⟨3606857,3887350⟩,
  ⟨3606817,3887314⟩,
  ⟨3606777,3887278⟩,
  ⟨3606737,3887241⟩,
  ⟨3606697,3887205⟩,
  ⟨3606657,3887169⟩,
  ⟨3606617,3887133⟩,
  ⟨3606577,3887097⟩,
  ⟨3606537,3887060⟩,
  ⟨3606496,3887024⟩,
  ⟨3606456,3886988⟩,
  ⟨3606416,3886952⟩,
  ⟨3606376,3886916⟩,
  ⟨3606336,3886879⟩,
  ⟨3606296,3886843⟩,
  ⟨3606256,3886807⟩,
  ⟨3606216,3886771⟩,
  ⟨3606176,3886735⟩,
  ⟨3606136,3886699⟩,
  ⟨3606096,3886662⟩,
  ⟨3606056,3886626⟩,
  ⟨3606016,3886590⟩,
  ⟨3605976,3886554⟩,
  ⟨3605936,3886518⟩,
  ⟨3605896,3886482⟩,
  ⟨3605856,3886445⟩,
  ⟨3605816,3886409⟩,
  ⟨3605776,3886373⟩,
  ⟨3605736,3886337⟩,
  ⟨3605696,3886301⟩
]

theorem screenB585100Block13408_13440 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13408 screenB585100Boundary13440 screenB585100Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13408 screenB585100Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13440_13472 : List CellEndpoint := [
  ⟨3605656,3886265⟩,
  ⟨3605616,3886229⟩,
  ⟨3605576,3886192⟩,
  ⟨3605536,3886156⟩,
  ⟨3605496,3886120⟩,
  ⟨3605456,3886084⟩,
  ⟨3605416,3886048⟩,
  ⟨3605376,3886012⟩,
  ⟨3605336,3885976⟩,
  ⟨3605296,3885940⟩,
  ⟨3605256,3885903⟩,
  ⟨3605216,3885867⟩,
  ⟨3605176,3885831⟩,
  ⟨3605136,3885795⟩,
  ⟨3605096,3885759⟩,
  ⟨3605056,3885723⟩,
  ⟨3605016,3885687⟩,
  ⟨3604976,3885651⟩,
  ⟨3604936,3885615⟩,
  ⟨3604896,3885578⟩,
  ⟨3604856,3885542⟩,
  ⟨3604816,3885506⟩,
  ⟨3604776,3885470⟩,
  ⟨3604736,3885434⟩,
  ⟨3604696,3885398⟩,
  ⟨3604656,3885362⟩,
  ⟨3604616,3885326⟩,
  ⟨3604576,3885290⟩,
  ⟨3604536,3885254⟩,
  ⟨3604496,3885218⟩,
  ⟨3604456,3885182⟩,
  ⟨3604417,3885145⟩
]

theorem screenB585100Block13440_13472 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13440 screenB585100Boundary13472 screenB585100Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13440 screenB585100Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13472_13504 : List CellEndpoint := [
  ⟨3604377,3885109⟩,
  ⟨3604337,3885073⟩,
  ⟨3604297,3885037⟩,
  ⟨3604257,3885001⟩,
  ⟨3604217,3884965⟩,
  ⟨3604177,3884929⟩,
  ⟨3604137,3884893⟩,
  ⟨3604097,3884857⟩,
  ⟨3604057,3884821⟩,
  ⟨3604017,3884785⟩,
  ⟨3603977,3884749⟩,
  ⟨3603937,3884713⟩,
  ⟨3603897,3884677⟩,
  ⟨3603858,3884641⟩,
  ⟨3603818,3884605⟩,
  ⟨3603778,3884569⟩,
  ⟨3603738,3884533⟩,
  ⟨3603698,3884497⟩,
  ⟨3603658,3884461⟩,
  ⟨3603618,3884425⟩,
  ⟨3603578,3884389⟩,
  ⟨3603538,3884353⟩,
  ⟨3603498,3884316⟩,
  ⟨3603459,3884280⟩,
  ⟨3603419,3884244⟩,
  ⟨3603379,3884208⟩,
  ⟨3603339,3884172⟩,
  ⟨3603299,3884136⟩,
  ⟨3603259,3884100⟩,
  ⟨3603219,3884064⟩,
  ⟨3603179,3884028⟩,
  ⟨3603140,3883992⟩
]

theorem screenB585100Block13472_13504 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13472 screenB585100Boundary13504 screenB585100Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13472 screenB585100Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13504_13536 : List CellEndpoint := [
  ⟨3603100,3883956⟩,
  ⟨3603060,3883920⟩,
  ⟨3603020,3883884⟩,
  ⟨3602980,3883849⟩,
  ⟨3602940,3883813⟩,
  ⟨3602900,3883777⟩,
  ⟨3602861,3883741⟩,
  ⟨3602821,3883705⟩,
  ⟨3602781,3883669⟩,
  ⟨3602741,3883633⟩,
  ⟨3602701,3883597⟩,
  ⟨3602661,3883561⟩,
  ⟨3602622,3883525⟩,
  ⟨3602582,3883489⟩,
  ⟨3602542,3883453⟩,
  ⟨3602502,3883417⟩,
  ⟨3602462,3883381⟩,
  ⟨3602422,3883345⟩,
  ⟨3602383,3883309⟩,
  ⟨3602343,3883273⟩,
  ⟨3602303,3883237⟩,
  ⟨3602263,3883201⟩,
  ⟨3602223,3883165⟩,
  ⟨3602184,3883129⟩,
  ⟨3602144,3883093⟩,
  ⟨3602104,3883057⟩,
  ⟨3602064,3883022⟩,
  ⟨3602024,3882986⟩,
  ⟨3601985,3882950⟩,
  ⟨3601945,3882914⟩,
  ⟨3601905,3882878⟩,
  ⟨3601865,3882842⟩
]

theorem screenB585100Block13504_13536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13504 screenB585100Boundary13536 screenB585100Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13504 screenB585100Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13536_13568 : List CellEndpoint := [
  ⟨3601825,3882806⟩,
  ⟨3601786,3882770⟩,
  ⟨3601746,3882734⟩,
  ⟨3601706,3882698⟩,
  ⟨3601666,3882662⟩,
  ⟨3601626,3882626⟩,
  ⟨3601587,3882591⟩,
  ⟨3601547,3882555⟩,
  ⟨3601507,3882519⟩,
  ⟨3601467,3882483⟩,
  ⟨3601428,3882447⟩,
  ⟨3601388,3882411⟩,
  ⟨3601348,3882375⟩,
  ⟨3601308,3882339⟩,
  ⟨3601269,3882303⟩,
  ⟨3601229,3882268⟩,
  ⟨3601189,3882232⟩,
  ⟨3601149,3882196⟩,
  ⟨3601110,3882160⟩,
  ⟨3601070,3882124⟩,
  ⟨3601030,3882088⟩,
  ⟨3600990,3882052⟩,
  ⟨3600951,3882016⟩,
  ⟨3600911,3881981⟩,
  ⟨3600871,3881945⟩,
  ⟨3600831,3881909⟩,
  ⟨3600792,3881873⟩,
  ⟨3600752,3881837⟩,
  ⟨3600712,3881801⟩,
  ⟨3600673,3881765⟩,
  ⟨3600633,3881730⟩,
  ⟨3600593,3881694⟩
]

theorem screenB585100Block13536_13568 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13536 screenB585100Boundary13568 screenB585100Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13536 screenB585100Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13568_13600 : List CellEndpoint := [
  ⟨3600553,3881658⟩,
  ⟨3600514,3881622⟩,
  ⟨3600474,3881586⟩,
  ⟨3600434,3881550⟩,
  ⟨3600395,3881515⟩,
  ⟨3600355,3881479⟩,
  ⟨3600315,3881443⟩,
  ⟨3600275,3881407⟩,
  ⟨3600236,3881371⟩,
  ⟨3600196,3881335⟩,
  ⟨3600156,3881300⟩,
  ⟨3600117,3881264⟩,
  ⟨3600077,3881228⟩,
  ⟨3600037,3881192⟩,
  ⟨3599998,3881156⟩,
  ⟨3599958,3881121⟩,
  ⟨3599918,3881085⟩,
  ⟨3599879,3881049⟩,
  ⟨3599839,3881013⟩,
  ⟨3599799,3880977⟩,
  ⟨3599760,3880942⟩,
  ⟨3599720,3880906⟩,
  ⟨3599680,3880870⟩,
  ⟨3599641,3880834⟩,
  ⟨3599601,3880798⟩,
  ⟨3599561,3880763⟩,
  ⟨3599522,3880727⟩,
  ⟨3599482,3880691⟩,
  ⟨3599442,3880655⟩,
  ⟨3599403,3880620⟩,
  ⟨3599363,3880584⟩,
  ⟨3599323,3880548⟩
]

theorem screenB585100Block13568_13600 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13568 screenB585100Boundary13600 screenB585100Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13568 screenB585100Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13600_13632 : List CellEndpoint := [
  ⟨3599284,3880512⟩,
  ⟨3599244,3880476⟩,
  ⟨3599204,3880441⟩,
  ⟨3599165,3880405⟩,
  ⟨3599125,3880369⟩,
  ⟨3599086,3880333⟩,
  ⟨3599046,3880298⟩,
  ⟨3599006,3880262⟩,
  ⟨3598967,3880226⟩,
  ⟨3598927,3880190⟩,
  ⟨3598887,3880155⟩,
  ⟨3598848,3880119⟩,
  ⟨3598808,3880083⟩,
  ⟨3598769,3880047⟩,
  ⟨3598729,3880012⟩,
  ⟨3598689,3879976⟩,
  ⟨3598650,3879940⟩,
  ⟨3598610,3879905⟩,
  ⟨3598571,3879869⟩,
  ⟨3598531,3879833⟩,
  ⟨3598491,3879797⟩,
  ⟨3598452,3879762⟩,
  ⟨3598412,3879726⟩,
  ⟨3598373,3879690⟩,
  ⟨3598333,3879655⟩,
  ⟨3598293,3879619⟩,
  ⟨3598254,3879583⟩,
  ⟨3598214,3879547⟩,
  ⟨3598175,3879512⟩,
  ⟨3598135,3879476⟩,
  ⟨3598096,3879440⟩,
  ⟨3598056,3879405⟩
]

theorem screenB585100Block13600_13632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13600 screenB585100Boundary13632 screenB585100Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13600 screenB585100Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13632_13664 : List CellEndpoint := [
  ⟨3598016,3879369⟩,
  ⟨3597977,3879333⟩,
  ⟨3597937,3879298⟩,
  ⟨3597898,3879262⟩,
  ⟨3597858,3879226⟩,
  ⟨3597819,3879191⟩,
  ⟨3597779,3879155⟩,
  ⟨3597739,3879119⟩,
  ⟨3597700,3879084⟩,
  ⟨3597660,3879048⟩,
  ⟨3597621,3879012⟩,
  ⟨3597581,3878976⟩,
  ⟨3597542,3878941⟩,
  ⟨3597502,3878905⟩,
  ⟨3597463,3878870⟩,
  ⟨3597423,3878834⟩,
  ⟨3597384,3878798⟩,
  ⟨3597344,3878763⟩,
  ⟨3597305,3878727⟩,
  ⟨3597265,3878691⟩,
  ⟨3597226,3878656⟩,
  ⟨3597186,3878620⟩,
  ⟨3597146,3878584⟩,
  ⟨3597107,3878549⟩,
  ⟨3597067,3878513⟩,
  ⟨3597028,3878477⟩,
  ⟨3596988,3878442⟩,
  ⟨3596949,3878406⟩,
  ⟨3596909,3878371⟩,
  ⟨3596870,3878335⟩,
  ⟨3596830,3878299⟩,
  ⟨3596791,3878264⟩
]

theorem screenB585100Block13632_13664 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13632 screenB585100Boundary13664 screenB585100Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13632 screenB585100Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13664_13696 : List CellEndpoint := [
  ⟨3596751,3878228⟩,
  ⟨3596712,3878192⟩,
  ⟨3596672,3878157⟩,
  ⟨3596633,3878121⟩,
  ⟨3596593,3878086⟩,
  ⟨3596554,3878050⟩,
  ⟨3596514,3878014⟩,
  ⟨3596475,3877979⟩,
  ⟨3596436,3877943⟩,
  ⟨3596396,3877908⟩,
  ⟨3596357,3877872⟩,
  ⟨3596317,3877836⟩,
  ⟨3596278,3877801⟩,
  ⟨3596238,3877765⟩,
  ⟨3596199,3877730⟩,
  ⟨3596159,3877694⟩,
  ⟨3596120,3877658⟩,
  ⟨3596080,3877623⟩,
  ⟨3596041,3877587⟩,
  ⟨3596001,3877552⟩,
  ⟨3595962,3877516⟩,
  ⟨3595923,3877481⟩,
  ⟨3595883,3877445⟩,
  ⟨3595844,3877409⟩,
  ⟨3595804,3877374⟩,
  ⟨3595765,3877338⟩,
  ⟨3595725,3877303⟩,
  ⟨3595686,3877267⟩,
  ⟨3595646,3877232⟩,
  ⟨3595607,3877196⟩,
  ⟨3595568,3877161⟩,
  ⟨3595528,3877125⟩
]

theorem screenB585100Block13664_13696 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13664 screenB585100Boundary13696 screenB585100Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13664 screenB585100Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13696_13728 : List CellEndpoint := [
  ⟨3595489,3877090⟩,
  ⟨3595449,3877054⟩,
  ⟨3595410,3877018⟩,
  ⟨3595370,3876983⟩,
  ⟨3595331,3876947⟩,
  ⟨3595292,3876912⟩,
  ⟨3595252,3876876⟩,
  ⟨3595213,3876841⟩,
  ⟨3595173,3876805⟩,
  ⟨3595134,3876770⟩,
  ⟨3595095,3876734⟩,
  ⟨3595055,3876699⟩,
  ⟨3595016,3876663⟩,
  ⟨3594976,3876628⟩,
  ⟨3594937,3876592⟩,
  ⟨3594898,3876557⟩,
  ⟨3594858,3876521⟩,
  ⟨3594819,3876486⟩,
  ⟨3594780,3876450⟩,
  ⟨3594740,3876415⟩,
  ⟨3594701,3876379⟩,
  ⟨3594661,3876344⟩,
  ⟨3594622,3876308⟩,
  ⟨3594583,3876273⟩,
  ⟨3594543,3876237⟩,
  ⟨3594504,3876202⟩,
  ⟨3594465,3876166⟩,
  ⟨3594425,3876131⟩,
  ⟨3594386,3876095⟩,
  ⟨3594346,3876060⟩,
  ⟨3594307,3876024⟩,
  ⟨3594268,3875989⟩
]

theorem screenB585100Block13696_13728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13696 screenB585100Boundary13728 screenB585100Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13696 screenB585100Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13728_13760 : List CellEndpoint := [
  ⟨3594228,3875953⟩,
  ⟨3594189,3875918⟩,
  ⟨3594150,3875882⟩,
  ⟨3594110,3875847⟩,
  ⟨3594071,3875811⟩,
  ⟨3594032,3875776⟩,
  ⟨3593992,3875741⟩,
  ⟨3593953,3875705⟩,
  ⟨3593914,3875670⟩,
  ⟨3593874,3875634⟩,
  ⟨3593835,3875599⟩,
  ⟨3593796,3875563⟩,
  ⟨3593756,3875528⟩,
  ⟨3593717,3875492⟩,
  ⟨3593678,3875457⟩,
  ⟨3593638,3875422⟩,
  ⟨3593599,3875386⟩,
  ⟨3593560,3875351⟩,
  ⟨3593520,3875315⟩,
  ⟨3593481,3875280⟩,
  ⟨3593442,3875244⟩,
  ⟨3593402,3875209⟩,
  ⟨3593363,3875174⟩,
  ⟨3593324,3875138⟩,
  ⟨3593285,3875103⟩,
  ⟨3593245,3875067⟩,
  ⟨3593206,3875032⟩,
  ⟨3593167,3874997⟩,
  ⟨3593127,3874961⟩,
  ⟨3593088,3874926⟩,
  ⟨3593049,3874890⟩,
  ⟨3593010,3874855⟩
]

theorem screenB585100Block13728_13760 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13728 screenB585100Boundary13760 screenB585100Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13728 screenB585100Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13760_13792 : List CellEndpoint := [
  ⟨3592970,3874820⟩,
  ⟨3592931,3874784⟩,
  ⟨3592892,3874749⟩,
  ⟨3592852,3874713⟩,
  ⟨3592813,3874678⟩,
  ⟨3592774,3874643⟩,
  ⟨3592735,3874607⟩,
  ⟨3592695,3874572⟩,
  ⟨3592656,3874536⟩,
  ⟨3592617,3874501⟩,
  ⟨3592578,3874466⟩,
  ⟨3592538,3874430⟩,
  ⟨3592499,3874395⟩,
  ⟨3592460,3874360⟩,
  ⟨3592421,3874324⟩,
  ⟨3592381,3874289⟩,
  ⟨3592342,3874253⟩,
  ⟨3592303,3874218⟩,
  ⟨3592264,3874183⟩,
  ⟨3592224,3874147⟩,
  ⟨3592185,3874112⟩,
  ⟨3592146,3874077⟩,
  ⟨3592107,3874041⟩,
  ⟨3592068,3874006⟩,
  ⟨3592028,3873971⟩,
  ⟨3591989,3873935⟩,
  ⟨3591950,3873900⟩,
  ⟨3591911,3873865⟩,
  ⟨3591871,3873829⟩,
  ⟨3591832,3873794⟩,
  ⟨3591793,3873759⟩,
  ⟨3591754,3873723⟩
]

theorem screenB585100Block13760_13792 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13760 screenB585100Boundary13792 screenB585100Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13760 screenB585100Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13792_13824 : List CellEndpoint := [
  ⟨3591715,3873688⟩,
  ⟨3591675,3873653⟩,
  ⟨3591636,3873617⟩,
  ⟨3591597,3873582⟩,
  ⟨3591558,3873547⟩,
  ⟨3591519,3873511⟩,
  ⟨3591479,3873476⟩,
  ⟨3591440,3873441⟩,
  ⟨3591401,3873406⟩,
  ⟨3591362,3873370⟩,
  ⟨3591323,3873335⟩,
  ⟨3591284,3873300⟩,
  ⟨3591244,3873264⟩,
  ⟨3591205,3873229⟩,
  ⟨3591166,3873194⟩,
  ⟨3591127,3873158⟩,
  ⟨3591088,3873123⟩,
  ⟨3591048,3873088⟩,
  ⟨3591009,3873053⟩,
  ⟨3590970,3873017⟩,
  ⟨3590931,3872982⟩,
  ⟨3590892,3872947⟩,
  ⟨3590853,3872911⟩,
  ⟨3590813,3872876⟩,
  ⟨3590774,3872841⟩,
  ⟨3590735,3872806⟩,
  ⟨3590696,3872770⟩,
  ⟨3590657,3872735⟩,
  ⟨3590618,3872700⟩,
  ⟨3590579,3872665⟩,
  ⟨3590539,3872629⟩,
  ⟨3590500,3872594⟩
]

theorem screenB585100Block13792_13824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13792 screenB585100Boundary13824 screenB585100Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13792 screenB585100Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13824_13856 : List CellEndpoint := [
  ⟨3590461,3872559⟩,
  ⟨3590422,3872524⟩,
  ⟨3590383,3872488⟩,
  ⟨3590344,3872453⟩,
  ⟨3590305,3872418⟩,
  ⟨3590265,3872383⟩,
  ⟨3590226,3872347⟩,
  ⟨3590187,3872312⟩,
  ⟨3590148,3872277⟩,
  ⟨3590109,3872242⟩,
  ⟨3590070,3872206⟩,
  ⟨3590031,3872171⟩,
  ⟨3589992,3872136⟩,
  ⟨3589953,3872101⟩,
  ⟨3589913,3872066⟩,
  ⟨3589874,3872030⟩,
  ⟨3589835,3871995⟩,
  ⟨3589796,3871960⟩,
  ⟨3589757,3871925⟩,
  ⟨3589718,3871890⟩,
  ⟨3589679,3871854⟩,
  ⟨3589640,3871819⟩,
  ⟨3589601,3871784⟩,
  ⟨3589562,3871749⟩,
  ⟨3589523,3871713⟩,
  ⟨3589483,3871678⟩,
  ⟨3589444,3871643⟩,
  ⟨3589405,3871608⟩,
  ⟨3589366,3871573⟩,
  ⟨3589327,3871538⟩,
  ⟨3589288,3871502⟩,
  ⟨3589249,3871467⟩
]

theorem screenB585100Block13824_13856 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13824 screenB585100Boundary13856 screenB585100Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13824 screenB585100Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13856_13888 : List CellEndpoint := [
  ⟨3589210,3871432⟩,
  ⟨3589171,3871397⟩,
  ⟨3589132,3871362⟩,
  ⟨3589093,3871326⟩,
  ⟨3589054,3871291⟩,
  ⟨3589015,3871256⟩,
  ⟨3588976,3871221⟩,
  ⟨3588936,3871186⟩,
  ⟨3588897,3871151⟩,
  ⟨3588858,3871115⟩,
  ⟨3588819,3871080⟩,
  ⟨3588780,3871045⟩,
  ⟨3588741,3871010⟩,
  ⟨3588702,3870975⟩,
  ⟨3588663,3870940⟩,
  ⟨3588624,3870905⟩,
  ⟨3588585,3870869⟩,
  ⟨3588546,3870834⟩,
  ⟨3588507,3870799⟩,
  ⟨3588468,3870764⟩,
  ⟨3588429,3870729⟩,
  ⟨3588390,3870694⟩,
  ⟨3588351,3870659⟩,
  ⟨3588312,3870624⟩,
  ⟨3588273,3870588⟩,
  ⟨3588234,3870553⟩,
  ⟨3588195,3870518⟩,
  ⟨3588156,3870483⟩,
  ⟨3588117,3870448⟩,
  ⟨3588078,3870413⟩,
  ⟨3588039,3870378⟩,
  ⟨3588000,3870343⟩
]

theorem screenB585100Block13856_13888 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13856 screenB585100Boundary13888 screenB585100Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13856 screenB585100Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13888_13920 : List CellEndpoint := [
  ⟨3587961,3870307⟩,
  ⟨3587922,3870272⟩,
  ⟨3587883,3870237⟩,
  ⟨3587844,3870202⟩,
  ⟨3587805,3870167⟩,
  ⟨3587766,3870132⟩,
  ⟨3587727,3870097⟩,
  ⟨3587688,3870062⟩,
  ⟨3587649,3870027⟩,
  ⟨3587610,3869992⟩,
  ⟨3587571,3869957⟩,
  ⟨3587532,3869921⟩,
  ⟨3587493,3869886⟩,
  ⟨3587454,3869851⟩,
  ⟨3587415,3869816⟩,
  ⟨3587376,3869781⟩,
  ⟨3587337,3869746⟩,
  ⟨3587298,3869711⟩,
  ⟨3587259,3869676⟩,
  ⟨3587220,3869641⟩,
  ⟨3587181,3869606⟩,
  ⟨3587143,3869571⟩,
  ⟨3587104,3869536⟩,
  ⟨3587065,3869501⟩,
  ⟨3587026,3869466⟩,
  ⟨3586987,3869431⟩,
  ⟨3586948,3869395⟩,
  ⟨3586909,3869360⟩,
  ⟨3586870,3869325⟩,
  ⟨3586831,3869290⟩,
  ⟨3586792,3869255⟩,
  ⟨3586753,3869220⟩
]

theorem screenB585100Block13888_13920 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13888 screenB585100Boundary13920 screenB585100Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13888 screenB585100Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13920_13952 : List CellEndpoint := [
  ⟨3586714,3869185⟩,
  ⟨3586675,3869150⟩,
  ⟨3586636,3869115⟩,
  ⟨3586597,3869080⟩,
  ⟨3586559,3869045⟩,
  ⟨3586520,3869010⟩,
  ⟨3586481,3868975⟩,
  ⟨3586442,3868940⟩,
  ⟨3586403,3868905⟩,
  ⟨3586364,3868870⟩,
  ⟨3586325,3868835⟩,
  ⟨3586286,3868800⟩,
  ⟨3586247,3868765⟩,
  ⟨3586208,3868730⟩,
  ⟨3586170,3868695⟩,
  ⟨3586131,3868660⟩,
  ⟨3586092,3868625⟩,
  ⟨3586053,3868590⟩,
  ⟨3586014,3868555⟩,
  ⟨3585975,3868520⟩,
  ⟨3585936,3868485⟩,
  ⟨3585897,3868450⟩,
  ⟨3585859,3868415⟩,
  ⟨3585820,3868380⟩,
  ⟨3585781,3868345⟩,
  ⟨3585742,3868310⟩,
  ⟨3585703,3868275⟩,
  ⟨3585664,3868240⟩,
  ⟨3585625,3868205⟩,
  ⟨3585586,3868170⟩,
  ⟨3585548,3868135⟩,
  ⟨3585509,3868100⟩
]

theorem screenB585100Block13920_13952 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13920 screenB585100Boundary13952 screenB585100Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13920 screenB585100Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13952_13984 : List CellEndpoint := [
  ⟨3585470,3868065⟩,
  ⟨3585431,3868030⟩,
  ⟨3585392,3867995⟩,
  ⟨3585353,3867960⟩,
  ⟨3585315,3867925⟩,
  ⟨3585276,3867890⟩,
  ⟨3585237,3867856⟩,
  ⟨3585198,3867821⟩,
  ⟨3585159,3867786⟩,
  ⟨3585120,3867751⟩,
  ⟨3585082,3867716⟩,
  ⟨3585043,3867681⟩,
  ⟨3585004,3867646⟩,
  ⟨3584965,3867611⟩,
  ⟨3584926,3867576⟩,
  ⟨3584887,3867541⟩,
  ⟨3584849,3867506⟩,
  ⟨3584810,3867471⟩,
  ⟨3584771,3867436⟩,
  ⟨3584732,3867401⟩,
  ⟨3584693,3867366⟩,
  ⟨3584655,3867332⟩,
  ⟨3584616,3867297⟩,
  ⟨3584577,3867262⟩,
  ⟨3584538,3867227⟩,
  ⟨3584499,3867192⟩,
  ⟨3584461,3867157⟩,
  ⟨3584422,3867122⟩,
  ⟨3584383,3867087⟩,
  ⟨3584344,3867052⟩,
  ⟨3584305,3867017⟩,
  ⟨3584267,3866982⟩
]

theorem screenB585100Block13952_13984 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13952 screenB585100Boundary13984 screenB585100Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13952 screenB585100Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13984_14016 : List CellEndpoint := [
  ⟨3584228,3866948⟩,
  ⟨3584189,3866913⟩,
  ⟨3584150,3866878⟩,
  ⟨3584111,3866843⟩,
  ⟨3584073,3866808⟩,
  ⟨3584034,3866773⟩,
  ⟨3583995,3866738⟩,
  ⟨3583956,3866703⟩,
  ⟨3583918,3866668⟩,
  ⟨3583879,3866634⟩,
  ⟨3583840,3866599⟩,
  ⟨3583801,3866564⟩,
  ⟨3583762,3866529⟩,
  ⟨3583724,3866494⟩,
  ⟨3583685,3866459⟩,
  ⟨3583646,3866424⟩,
  ⟨3583607,3866390⟩,
  ⟨3583569,3866355⟩,
  ⟨3583530,3866320⟩,
  ⟨3583491,3866285⟩,
  ⟨3583452,3866250⟩,
  ⟨3583414,3866215⟩,
  ⟨3583375,3866180⟩,
  ⟨3583336,3866146⟩,
  ⟨3583298,3866111⟩,
  ⟨3583259,3866076⟩,
  ⟨3583220,3866041⟩,
  ⟨3583181,3866006⟩,
  ⟨3583143,3865971⟩,
  ⟨3583104,3865937⟩,
  ⟨3583065,3865902⟩,
  ⟨3583026,3865867⟩
]

theorem screenB585100Block13984_14016 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13984 screenB585100Boundary14016 screenB585100Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 13984 screenB585100Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14016_14048 : List CellEndpoint := [
  ⟨3582988,3865832⟩,
  ⟨3582949,3865797⟩,
  ⟨3582910,3865763⟩,
  ⟨3582872,3865728⟩,
  ⟨3582833,3865693⟩,
  ⟨3582794,3865658⟩,
  ⟨3582755,3865623⟩,
  ⟨3582717,3865588⟩,
  ⟨3582678,3865554⟩,
  ⟨3582639,3865519⟩,
  ⟨3582601,3865484⟩,
  ⟨3582562,3865449⟩,
  ⟨3582523,3865414⟩,
  ⟨3582485,3865380⟩,
  ⟨3582446,3865345⟩,
  ⟨3582407,3865310⟩,
  ⟨3582368,3865275⟩,
  ⟨3582330,3865240⟩,
  ⟨3582291,3865206⟩,
  ⟨3582252,3865171⟩,
  ⟨3582214,3865136⟩,
  ⟨3582175,3865101⟩,
  ⟨3582136,3865067⟩,
  ⟨3582098,3865032⟩,
  ⟨3582059,3864997⟩,
  ⟨3582020,3864962⟩,
  ⟨3581982,3864928⟩,
  ⟨3581943,3864893⟩,
  ⟨3581904,3864858⟩,
  ⟨3581866,3864823⟩,
  ⟨3581827,3864788⟩,
  ⟨3581788,3864754⟩
]

theorem screenB585100Block14016_14048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14016 screenB585100Boundary14048 screenB585100Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14016 screenB585100Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14048_14080 : List CellEndpoint := [
  ⟨3581750,3864719⟩,
  ⟨3581711,3864684⟩,
  ⟨3581673,3864649⟩,
  ⟨3581634,3864615⟩,
  ⟨3581595,3864580⟩,
  ⟨3581557,3864545⟩,
  ⟨3581518,3864511⟩,
  ⟨3581479,3864476⟩,
  ⟨3581441,3864441⟩,
  ⟨3581402,3864406⟩,
  ⟨3581363,3864372⟩,
  ⟨3581325,3864337⟩,
  ⟨3581286,3864302⟩,
  ⟨3581248,3864267⟩,
  ⟨3581209,3864233⟩,
  ⟨3581170,3864198⟩,
  ⟨3581132,3864163⟩,
  ⟨3581093,3864129⟩,
  ⟨3581055,3864094⟩,
  ⟨3581016,3864059⟩,
  ⟨3580977,3864024⟩,
  ⟨3580939,3863990⟩,
  ⟨3580900,3863955⟩,
  ⟨3580862,3863920⟩,
  ⟨3580823,3863886⟩,
  ⟨3580784,3863851⟩,
  ⟨3580746,3863816⟩,
  ⟨3580707,3863781⟩,
  ⟨3580669,3863747⟩,
  ⟨3580630,3863712⟩,
  ⟨3580591,3863677⟩,
  ⟨3580553,3863643⟩
]

theorem screenB585100Block14048_14080 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14048 screenB585100Boundary14080 screenB585100Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14048 screenB585100Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14080_14112 : List CellEndpoint := [
  ⟨3580514,3863608⟩,
  ⟨3580476,3863573⟩,
  ⟨3580437,3863539⟩,
  ⟨3580399,3863504⟩,
  ⟨3580360,3863469⟩,
  ⟨3580321,3863435⟩,
  ⟨3580283,3863400⟩,
  ⟨3580244,3863365⟩,
  ⟨3580206,3863331⟩,
  ⟨3580167,3863296⟩,
  ⟨3580129,3863261⟩,
  ⟨3580090,3863227⟩,
  ⟨3580052,3863192⟩,
  ⟨3580013,3863157⟩,
  ⟨3579974,3863123⟩,
  ⟨3579936,3863088⟩,
  ⟨3579897,3863053⟩,
  ⟨3579859,3863019⟩,
  ⟨3579820,3862984⟩,
  ⟨3579782,3862950⟩,
  ⟨3579743,3862915⟩,
  ⟨3579705,3862880⟩,
  ⟨3579666,3862846⟩,
  ⟨3579628,3862811⟩,
  ⟨3579589,3862776⟩,
  ⟨3579551,3862742⟩,
  ⟨3579512,3862707⟩,
  ⟨3579474,3862672⟩,
  ⟨3579435,3862638⟩,
  ⟨3579397,3862603⟩,
  ⟨3579358,3862569⟩,
  ⟨3579320,3862534⟩
]

theorem screenB585100Block14080_14112 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14080 screenB585100Boundary14112 screenB585100Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14080 screenB585100Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14112_14144 : List CellEndpoint := [
  ⟨3579281,3862499⟩,
  ⟨3579243,3862465⟩,
  ⟨3579204,3862430⟩,
  ⟨3579166,3862396⟩,
  ⟨3579127,3862361⟩,
  ⟨3579089,3862326⟩,
  ⟨3579050,3862292⟩,
  ⟨3579012,3862257⟩,
  ⟨3578973,3862223⟩,
  ⟨3578935,3862188⟩,
  ⟨3578896,3862153⟩,
  ⟨3578858,3862119⟩,
  ⟨3578819,3862084⟩,
  ⟨3578781,3862050⟩,
  ⟨3578742,3862015⟩,
  ⟨3578704,3861980⟩,
  ⟨3578665,3861946⟩,
  ⟨3578627,3861911⟩,
  ⟨3578588,3861877⟩,
  ⟨3578550,3861842⟩,
  ⟨3578511,3861808⟩,
  ⟨3578473,3861773⟩,
  ⟨3578434,3861738⟩,
  ⟨3578396,3861704⟩,
  ⟨3578358,3861669⟩,
  ⟨3578319,3861635⟩,
  ⟨3578281,3861600⟩,
  ⟨3578242,3861566⟩,
  ⟨3578204,3861531⟩,
  ⟨3578165,3861497⟩,
  ⟨3578127,3861462⟩,
  ⟨3578088,3861427⟩
]

theorem screenB585100Block14112_14144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14112 screenB585100Boundary14144 screenB585100Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14112 screenB585100Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14144_14176 : List CellEndpoint := [
  ⟨3578050,3861393⟩,
  ⟨3578012,3861358⟩,
  ⟨3577973,3861324⟩,
  ⟨3577935,3861289⟩,
  ⟨3577896,3861255⟩,
  ⟨3577858,3861220⟩,
  ⟨3577819,3861186⟩,
  ⟨3577781,3861151⟩,
  ⟨3577742,3861117⟩,
  ⟨3577704,3861082⟩,
  ⟨3577666,3861048⟩,
  ⟨3577627,3861013⟩,
  ⟨3577589,3860979⟩,
  ⟨3577550,3860944⟩,
  ⟨3577512,3860910⟩,
  ⟨3577474,3860875⟩,
  ⟨3577435,3860841⟩,
  ⟨3577397,3860806⟩,
  ⟨3577358,3860772⟩,
  ⟨3577320,3860737⟩,
  ⟨3577281,3860703⟩,
  ⟨3577243,3860668⟩,
  ⟨3577205,3860634⟩,
  ⟨3577166,3860599⟩,
  ⟨3577128,3860565⟩,
  ⟨3577090,3860530⟩,
  ⟨3577051,3860496⟩,
  ⟨3577013,3860461⟩,
  ⟨3576974,3860427⟩,
  ⟨3576936,3860392⟩,
  ⟨3576898,3860358⟩,
  ⟨3576859,3860323⟩
]

theorem screenB585100Block14144_14176 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14144 screenB585100Boundary14176 screenB585100Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14144 screenB585100Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14176_14208 : List CellEndpoint := [
  ⟨3576821,3860289⟩,
  ⟨3576782,3860254⟩,
  ⟨3576744,3860220⟩,
  ⟨3576706,3860185⟩,
  ⟨3576667,3860151⟩,
  ⟨3576629,3860116⟩,
  ⟨3576591,3860082⟩,
  ⟨3576552,3860047⟩,
  ⟨3576514,3860013⟩,
  ⟨3576476,3859979⟩,
  ⟨3576437,3859944⟩,
  ⟨3576399,3859910⟩,
  ⟨3576361,3859875⟩,
  ⟨3576322,3859841⟩,
  ⟨3576284,3859806⟩,
  ⟨3576245,3859772⟩,
  ⟨3576207,3859737⟩,
  ⟨3576169,3859703⟩,
  ⟨3576130,3859669⟩,
  ⟨3576092,3859634⟩,
  ⟨3576054,3859600⟩,
  ⟨3576015,3859565⟩,
  ⟨3575977,3859531⟩,
  ⟨3575939,3859496⟩,
  ⟨3575900,3859462⟩,
  ⟨3575862,3859428⟩,
  ⟨3575824,3859393⟩,
  ⟨3575786,3859359⟩,
  ⟨3575747,3859324⟩,
  ⟨3575709,3859290⟩,
  ⟨3575671,3859255⟩,
  ⟨3575632,3859221⟩
]

theorem screenB585100Block14176_14208 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14176 screenB585100Boundary14208 screenB585100Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14176 screenB585100Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14208_14240 : List CellEndpoint := [
  ⟨3575594,3859187⟩,
  ⟨3575556,3859152⟩,
  ⟨3575517,3859118⟩,
  ⟨3575479,3859083⟩,
  ⟨3575441,3859049⟩,
  ⟨3575402,3859015⟩,
  ⟨3575364,3858980⟩,
  ⟨3575326,3858946⟩,
  ⟨3575288,3858911⟩,
  ⟨3575249,3858877⟩,
  ⟨3575211,3858843⟩,
  ⟨3575173,3858808⟩,
  ⟨3575134,3858774⟩,
  ⟨3575096,3858740⟩,
  ⟨3575058,3858705⟩,
  ⟨3575020,3858671⟩,
  ⟨3574981,3858636⟩,
  ⟨3574943,3858602⟩,
  ⟨3574905,3858568⟩,
  ⟨3574867,3858533⟩,
  ⟨3574828,3858499⟩,
  ⟨3574790,3858465⟩,
  ⟨3574752,3858430⟩,
  ⟨3574714,3858396⟩,
  ⟨3574675,3858362⟩,
  ⟨3574637,3858327⟩,
  ⟨3574599,3858293⟩,
  ⟨3574561,3858259⟩,
  ⟨3574522,3858224⟩,
  ⟨3574484,3858190⟩,
  ⟨3574446,3858156⟩,
  ⟨3574408,3858121⟩
]

theorem screenB585100Block14208_14240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14208 screenB585100Boundary14240 screenB585100Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14208 screenB585100Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14240_14272 : List CellEndpoint := [
  ⟨3574369,3858087⟩,
  ⟨3574331,3858052⟩,
  ⟨3574293,3858018⟩,
  ⟨3574255,3857984⟩,
  ⟨3574216,3857950⟩,
  ⟨3574178,3857915⟩,
  ⟨3574140,3857881⟩,
  ⟨3574102,3857847⟩,
  ⟨3574063,3857812⟩,
  ⟨3574025,3857778⟩,
  ⟨3573987,3857744⟩,
  ⟨3573949,3857709⟩,
  ⟨3573911,3857675⟩,
  ⟨3573872,3857641⟩,
  ⟨3573834,3857606⟩,
  ⟨3573796,3857572⟩,
  ⟨3573758,3857538⟩,
  ⟨3573720,3857503⟩,
  ⟨3573681,3857469⟩,
  ⟨3573643,3857435⟩,
  ⟨3573605,3857401⟩,
  ⟨3573567,3857366⟩,
  ⟨3573529,3857332⟩,
  ⟨3573490,3857298⟩,
  ⟨3573452,3857263⟩,
  ⟨3573414,3857229⟩,
  ⟨3573376,3857195⟩,
  ⟨3573338,3857161⟩,
  ⟨3573300,3857126⟩,
  ⟨3573261,3857092⟩,
  ⟨3573223,3857058⟩,
  ⟨3573185,3857023⟩
]

theorem screenB585100Block14240_14272 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14240 screenB585100Boundary14272 screenB585100Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14240 screenB585100Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14272_14304 : List CellEndpoint := [
  ⟨3573147,3856989⟩,
  ⟨3573109,3856955⟩,
  ⟨3573071,3856921⟩,
  ⟨3573032,3856886⟩,
  ⟨3572994,3856852⟩,
  ⟨3572956,3856818⟩,
  ⟨3572918,3856784⟩,
  ⟨3572880,3856749⟩,
  ⟨3572842,3856715⟩,
  ⟨3572803,3856681⟩,
  ⟨3572765,3856647⟩,
  ⟨3572727,3856612⟩,
  ⟨3572689,3856578⟩,
  ⟨3572651,3856544⟩,
  ⟨3572613,3856510⟩,
  ⟨3572575,3856475⟩,
  ⟨3572536,3856441⟩,
  ⟨3572498,3856407⟩,
  ⟨3572460,3856373⟩,
  ⟨3572422,3856338⟩,
  ⟨3572384,3856304⟩,
  ⟨3572346,3856270⟩,
  ⟨3572308,3856236⟩,
  ⟨3572270,3856202⟩,
  ⟨3572231,3856167⟩,
  ⟨3572193,3856133⟩,
  ⟨3572155,3856099⟩,
  ⟨3572117,3856065⟩,
  ⟨3572079,3856031⟩,
  ⟨3572041,3855996⟩,
  ⟨3572003,3855962⟩,
  ⟨3571965,3855928⟩
]

theorem screenB585100Block14272_14304 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14272 screenB585100Boundary14304 screenB585100Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14272 screenB585100Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows14304_14336 : List CellEndpoint := [
  ⟨3571927,3855894⟩,
  ⟨3571888,3855860⟩,
  ⟨3571850,3855825⟩,
  ⟨3571812,3855791⟩,
  ⟨3571774,3855757⟩,
  ⟨3571736,3855723⟩,
  ⟨3571698,3855689⟩,
  ⟨3571660,3855654⟩,
  ⟨3571622,3855620⟩,
  ⟨3571584,3855586⟩,
  ⟨3571546,3855552⟩,
  ⟨3571507,3855518⟩,
  ⟨3571469,3855483⟩,
  ⟨3571431,3855449⟩,
  ⟨3571393,3855415⟩,
  ⟨3571355,3855381⟩,
  ⟨3571317,3855347⟩,
  ⟨3571279,3855313⟩,
  ⟨3571241,3855278⟩,
  ⟨3571203,3855244⟩,
  ⟨3571165,3855210⟩,
  ⟨3571127,3855176⟩,
  ⟨3571089,3855142⟩,
  ⟨3571051,3855108⟩,
  ⟨3571013,3855074⟩,
  ⟨3570975,3855039⟩,
  ⟨3570936,3855005⟩,
  ⟨3570898,3854971⟩,
  ⟨3570860,3854937⟩,
  ⟨3570822,3854903⟩,
  ⟨3570784,3854869⟩,
  ⟨3570746,3854835⟩
]

theorem screenB585100Block14304_14336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14304 screenB585100Boundary14336 screenB585100Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 14304 screenB585100Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows13312_13376 : List CellEndpoint := screenB585100Rows13312_13344++screenB585100Rows13344_13376
theorem screenB585100Block13312_13376 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13312 screenB585100Boundary13376 screenB585100Rows13312_13376 :=
  screenB585100Block13312_13344.append screenB585100Block13344_13376

def screenB585100Rows13376_13440 : List CellEndpoint := screenB585100Rows13376_13408++screenB585100Rows13408_13440
theorem screenB585100Block13376_13440 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13376 screenB585100Boundary13440 screenB585100Rows13376_13440 :=
  screenB585100Block13376_13408.append screenB585100Block13408_13440

def screenB585100Rows13312_13440 : List CellEndpoint := screenB585100Rows13312_13376++screenB585100Rows13376_13440
theorem screenB585100Block13312_13440 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13312 screenB585100Boundary13440 screenB585100Rows13312_13440 :=
  screenB585100Block13312_13376.append screenB585100Block13376_13440

def screenB585100Rows13440_13504 : List CellEndpoint := screenB585100Rows13440_13472++screenB585100Rows13472_13504
theorem screenB585100Block13440_13504 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13440 screenB585100Boundary13504 screenB585100Rows13440_13504 :=
  screenB585100Block13440_13472.append screenB585100Block13472_13504

def screenB585100Rows13504_13568 : List CellEndpoint := screenB585100Rows13504_13536++screenB585100Rows13536_13568
theorem screenB585100Block13504_13568 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13504 screenB585100Boundary13568 screenB585100Rows13504_13568 :=
  screenB585100Block13504_13536.append screenB585100Block13536_13568

def screenB585100Rows13440_13568 : List CellEndpoint := screenB585100Rows13440_13504++screenB585100Rows13504_13568
theorem screenB585100Block13440_13568 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13440 screenB585100Boundary13568 screenB585100Rows13440_13568 :=
  screenB585100Block13440_13504.append screenB585100Block13504_13568

def screenB585100Rows13312_13568 : List CellEndpoint := screenB585100Rows13312_13440++screenB585100Rows13440_13568
theorem screenB585100Block13312_13568 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13312 screenB585100Boundary13568 screenB585100Rows13312_13568 :=
  screenB585100Block13312_13440.append screenB585100Block13440_13568

def screenB585100Rows13568_13632 : List CellEndpoint := screenB585100Rows13568_13600++screenB585100Rows13600_13632
theorem screenB585100Block13568_13632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13568 screenB585100Boundary13632 screenB585100Rows13568_13632 :=
  screenB585100Block13568_13600.append screenB585100Block13600_13632

def screenB585100Rows13632_13696 : List CellEndpoint := screenB585100Rows13632_13664++screenB585100Rows13664_13696
theorem screenB585100Block13632_13696 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13632 screenB585100Boundary13696 screenB585100Rows13632_13696 :=
  screenB585100Block13632_13664.append screenB585100Block13664_13696

def screenB585100Rows13568_13696 : List CellEndpoint := screenB585100Rows13568_13632++screenB585100Rows13632_13696
theorem screenB585100Block13568_13696 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13568 screenB585100Boundary13696 screenB585100Rows13568_13696 :=
  screenB585100Block13568_13632.append screenB585100Block13632_13696

def screenB585100Rows13696_13760 : List CellEndpoint := screenB585100Rows13696_13728++screenB585100Rows13728_13760
theorem screenB585100Block13696_13760 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13696 screenB585100Boundary13760 screenB585100Rows13696_13760 :=
  screenB585100Block13696_13728.append screenB585100Block13728_13760

def screenB585100Rows13760_13824 : List CellEndpoint := screenB585100Rows13760_13792++screenB585100Rows13792_13824
theorem screenB585100Block13760_13824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13760 screenB585100Boundary13824 screenB585100Rows13760_13824 :=
  screenB585100Block13760_13792.append screenB585100Block13792_13824

def screenB585100Rows13696_13824 : List CellEndpoint := screenB585100Rows13696_13760++screenB585100Rows13760_13824
theorem screenB585100Block13696_13824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13696 screenB585100Boundary13824 screenB585100Rows13696_13824 :=
  screenB585100Block13696_13760.append screenB585100Block13760_13824

def screenB585100Rows13568_13824 : List CellEndpoint := screenB585100Rows13568_13696++screenB585100Rows13696_13824
theorem screenB585100Block13568_13824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13568 screenB585100Boundary13824 screenB585100Rows13568_13824 :=
  screenB585100Block13568_13696.append screenB585100Block13696_13824

def screenB585100Rows13312_13824 : List CellEndpoint := screenB585100Rows13312_13568++screenB585100Rows13568_13824
theorem screenB585100Block13312_13824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13312 screenB585100Boundary13824 screenB585100Rows13312_13824 :=
  screenB585100Block13312_13568.append screenB585100Block13568_13824

def screenB585100Rows13824_13888 : List CellEndpoint := screenB585100Rows13824_13856++screenB585100Rows13856_13888
theorem screenB585100Block13824_13888 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13824 screenB585100Boundary13888 screenB585100Rows13824_13888 :=
  screenB585100Block13824_13856.append screenB585100Block13856_13888

def screenB585100Rows13888_13952 : List CellEndpoint := screenB585100Rows13888_13920++screenB585100Rows13920_13952
theorem screenB585100Block13888_13952 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13888 screenB585100Boundary13952 screenB585100Rows13888_13952 :=
  screenB585100Block13888_13920.append screenB585100Block13920_13952

def screenB585100Rows13824_13952 : List CellEndpoint := screenB585100Rows13824_13888++screenB585100Rows13888_13952
theorem screenB585100Block13824_13952 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13824 screenB585100Boundary13952 screenB585100Rows13824_13952 :=
  screenB585100Block13824_13888.append screenB585100Block13888_13952

def screenB585100Rows13952_14016 : List CellEndpoint := screenB585100Rows13952_13984++screenB585100Rows13984_14016
theorem screenB585100Block13952_14016 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13952 screenB585100Boundary14016 screenB585100Rows13952_14016 :=
  screenB585100Block13952_13984.append screenB585100Block13984_14016

def screenB585100Rows14016_14080 : List CellEndpoint := screenB585100Rows14016_14048++screenB585100Rows14048_14080
theorem screenB585100Block14016_14080 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14016 screenB585100Boundary14080 screenB585100Rows14016_14080 :=
  screenB585100Block14016_14048.append screenB585100Block14048_14080

def screenB585100Rows13952_14080 : List CellEndpoint := screenB585100Rows13952_14016++screenB585100Rows14016_14080
theorem screenB585100Block13952_14080 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13952 screenB585100Boundary14080 screenB585100Rows13952_14080 :=
  screenB585100Block13952_14016.append screenB585100Block14016_14080

def screenB585100Rows13824_14080 : List CellEndpoint := screenB585100Rows13824_13952++screenB585100Rows13952_14080
theorem screenB585100Block13824_14080 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13824 screenB585100Boundary14080 screenB585100Rows13824_14080 :=
  screenB585100Block13824_13952.append screenB585100Block13952_14080

def screenB585100Rows14080_14144 : List CellEndpoint := screenB585100Rows14080_14112++screenB585100Rows14112_14144
theorem screenB585100Block14080_14144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14080 screenB585100Boundary14144 screenB585100Rows14080_14144 :=
  screenB585100Block14080_14112.append screenB585100Block14112_14144

def screenB585100Rows14144_14208 : List CellEndpoint := screenB585100Rows14144_14176++screenB585100Rows14176_14208
theorem screenB585100Block14144_14208 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14144 screenB585100Boundary14208 screenB585100Rows14144_14208 :=
  screenB585100Block14144_14176.append screenB585100Block14176_14208

def screenB585100Rows14080_14208 : List CellEndpoint := screenB585100Rows14080_14144++screenB585100Rows14144_14208
theorem screenB585100Block14080_14208 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14080 screenB585100Boundary14208 screenB585100Rows14080_14208 :=
  screenB585100Block14080_14144.append screenB585100Block14144_14208

def screenB585100Rows14208_14272 : List CellEndpoint := screenB585100Rows14208_14240++screenB585100Rows14240_14272
theorem screenB585100Block14208_14272 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14208 screenB585100Boundary14272 screenB585100Rows14208_14272 :=
  screenB585100Block14208_14240.append screenB585100Block14240_14272

def screenB585100Rows14272_14336 : List CellEndpoint := screenB585100Rows14272_14304++screenB585100Rows14304_14336
theorem screenB585100Block14272_14336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14272 screenB585100Boundary14336 screenB585100Rows14272_14336 :=
  screenB585100Block14272_14304.append screenB585100Block14304_14336

def screenB585100Rows14208_14336 : List CellEndpoint := screenB585100Rows14208_14272++screenB585100Rows14272_14336
theorem screenB585100Block14208_14336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14208 screenB585100Boundary14336 screenB585100Rows14208_14336 :=
  screenB585100Block14208_14272.append screenB585100Block14272_14336

def screenB585100Rows14080_14336 : List CellEndpoint := screenB585100Rows14080_14208++screenB585100Rows14208_14336
theorem screenB585100Block14080_14336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14080 screenB585100Boundary14336 screenB585100Rows14080_14336 :=
  screenB585100Block14080_14208.append screenB585100Block14208_14336

def screenB585100Rows13824_14336 : List CellEndpoint := screenB585100Rows13824_14080++screenB585100Rows14080_14336
theorem screenB585100Block13824_14336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13824 screenB585100Boundary14336 screenB585100Rows13824_14336 :=
  screenB585100Block13824_14080.append screenB585100Block14080_14336

def screenB585100Rows13312_14336 : List CellEndpoint := screenB585100Rows13312_13824++screenB585100Rows13824_14336
theorem screenB585100Block13312_14336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary13312 screenB585100Boundary14336 screenB585100Rows13312_14336 :=
  screenB585100Block13312_13824.append screenB585100Block13824_14336

end V8.RealModel.ScreenGrid
