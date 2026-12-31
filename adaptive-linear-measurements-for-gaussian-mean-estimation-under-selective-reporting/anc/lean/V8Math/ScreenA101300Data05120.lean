import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows05120_05152 : List CellEndpoint := [
  ⟨3630125,3904672⟩,
  ⟨3630024,3904578⟩,
  ⟨3629923,3904483⟩,
  ⟨3629822,3904389⟩,
  ⟨3629721,3904294⟩,
  ⟨3629620,3904200⟩,
  ⟨3629519,3904105⟩,
  ⟨3629419,3904011⟩,
  ⟨3629318,3903917⟩,
  ⟨3629217,3903822⟩,
  ⟨3629116,3903728⟩,
  ⟨3629015,3903634⟩,
  ⟨3628915,3903539⟩,
  ⟨3628814,3903445⟩,
  ⟨3628713,3903351⟩,
  ⟨3628613,3903257⟩,
  ⟨3628512,3903163⟩,
  ⟨3628411,3903068⟩,
  ⟨3628311,3902974⟩,
  ⟨3628210,3902880⟩,
  ⟨3628109,3902786⟩,
  ⟨3628009,3902692⟩,
  ⟨3627908,3902598⟩,
  ⟨3627808,3902503⟩,
  ⟨3627707,3902409⟩,
  ⟨3627607,3902315⟩,
  ⟨3627506,3902221⟩,
  ⟨3627406,3902127⟩,
  ⟨3627305,3902033⟩,
  ⟨3627205,3901939⟩,
  ⟨3627104,3901845⟩,
  ⟨3627004,3901751⟩
]

theorem screenA101300Block05120_05152 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05120 screenA101300Boundary05152 screenA101300Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5120 screenA101300Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05152_05184 : List CellEndpoint := [
  ⟨3626903,3901657⟩,
  ⟨3626803,3901563⟩,
  ⟨3626703,3901469⟩,
  ⟨3626602,3901375⟩,
  ⟨3626502,3901282⟩,
  ⟨3626402,3901188⟩,
  ⟨3626301,3901094⟩,
  ⟨3626201,3901000⟩,
  ⟨3626101,3900906⟩,
  ⟨3626001,3900812⟩,
  ⟨3625900,3900719⟩,
  ⟨3625800,3900625⟩,
  ⟨3625700,3900531⟩,
  ⟨3625600,3900437⟩,
  ⟨3625500,3900343⟩,
  ⟨3625399,3900250⟩,
  ⟨3625299,3900156⟩,
  ⟨3625199,3900062⟩,
  ⟨3625099,3899969⟩,
  ⟨3624999,3899875⟩,
  ⟨3624899,3899781⟩,
  ⟨3624799,3899688⟩,
  ⟨3624699,3899594⟩,
  ⟨3624599,3899501⟩,
  ⟨3624499,3899407⟩,
  ⟨3624399,3899313⟩,
  ⟨3624299,3899220⟩,
  ⟨3624199,3899126⟩,
  ⟨3624099,3899033⟩,
  ⟨3623999,3898939⟩,
  ⟨3623899,3898846⟩,
  ⟨3623799,3898752⟩
]

theorem screenA101300Block05152_05184 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05152 screenA101300Boundary05184 screenA101300Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5152 screenA101300Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05184_05216 : List CellEndpoint := [
  ⟨3623699,3898659⟩,
  ⟨3623600,3898566⟩,
  ⟨3623500,3898472⟩,
  ⟨3623400,3898379⟩,
  ⟨3623300,3898285⟩,
  ⟨3623200,3898192⟩,
  ⟨3623101,3898099⟩,
  ⟨3623001,3898005⟩,
  ⟨3622901,3897912⟩,
  ⟨3622801,3897819⟩,
  ⟨3622702,3897726⟩,
  ⟨3622602,3897632⟩,
  ⟨3622502,3897539⟩,
  ⟨3622403,3897446⟩,
  ⟨3622303,3897353⟩,
  ⟨3622203,3897259⟩,
  ⟨3622104,3897166⟩,
  ⟨3622004,3897073⟩,
  ⟨3621905,3896980⟩,
  ⟨3621805,3896887⟩,
  ⟨3621706,3896794⟩,
  ⟨3621606,3896700⟩,
  ⟨3621507,3896607⟩,
  ⟨3621407,3896514⟩,
  ⟨3621308,3896421⟩,
  ⟨3621208,3896328⟩,
  ⟨3621109,3896235⟩,
  ⟨3621009,3896142⟩,
  ⟨3620910,3896049⟩,
  ⟨3620811,3895956⟩,
  ⟨3620711,3895863⟩,
  ⟨3620612,3895770⟩
]

theorem screenA101300Block05184_05216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05184 screenA101300Boundary05216 screenA101300Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5184 screenA101300Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05216_05248 : List CellEndpoint := [
  ⟨3620513,3895677⟩,
  ⟨3620413,3895584⟩,
  ⟨3620314,3895491⟩,
  ⟨3620215,3895399⟩,
  ⟨3620115,3895306⟩,
  ⟨3620016,3895213⟩,
  ⟨3619917,3895120⟩,
  ⟨3619818,3895027⟩,
  ⟨3619718,3894934⟩,
  ⟨3619619,3894842⟩,
  ⟨3619520,3894749⟩,
  ⟨3619421,3894656⟩,
  ⟨3619322,3894563⟩,
  ⟨3619223,3894471⟩,
  ⟨3619124,3894378⟩,
  ⟨3619024,3894285⟩,
  ⟨3618925,3894193⟩,
  ⟨3618826,3894100⟩,
  ⟨3618727,3894007⟩,
  ⟨3618628,3893915⟩,
  ⟨3618529,3893822⟩,
  ⟨3618430,3893729⟩,
  ⟨3618331,3893637⟩,
  ⟨3618232,3893544⟩,
  ⟨3618133,3893452⟩,
  ⟨3618034,3893359⟩,
  ⟨3617936,3893267⟩,
  ⟨3617837,3893174⟩,
  ⟨3617738,3893082⟩,
  ⟨3617639,3892989⟩,
  ⟨3617540,3892897⟩,
  ⟨3617441,3892804⟩
]

theorem screenA101300Block05216_05248 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05216 screenA101300Boundary05248 screenA101300Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5216 screenA101300Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05248_05280 : List CellEndpoint := [
  ⟨3617342,3892712⟩,
  ⟨3617244,3892619⟩,
  ⟨3617145,3892527⟩,
  ⟨3617046,3892435⟩,
  ⟨3616947,3892342⟩,
  ⟨3616849,3892250⟩,
  ⟨3616750,3892157⟩,
  ⟨3616651,3892065⟩,
  ⟨3616553,3891973⟩,
  ⟨3616454,3891881⟩,
  ⟨3616355,3891788⟩,
  ⟨3616257,3891696⟩,
  ⟨3616158,3891604⟩,
  ⟨3616059,3891512⟩,
  ⟨3615961,3891419⟩,
  ⟨3615862,3891327⟩,
  ⟨3615764,3891235⟩,
  ⟨3615665,3891143⟩,
  ⟨3615567,3891051⟩,
  ⟨3615468,3890959⟩,
  ⟨3615370,3890866⟩,
  ⟨3615271,3890774⟩,
  ⟨3615173,3890682⟩,
  ⟨3615074,3890590⟩,
  ⟨3614976,3890498⟩,
  ⟨3614877,3890406⟩,
  ⟨3614779,3890314⟩,
  ⟨3614681,3890222⟩,
  ⟨3614582,3890130⟩,
  ⟨3614484,3890038⟩,
  ⟨3614386,3889946⟩,
  ⟨3614287,3889854⟩
]

theorem screenA101300Block05248_05280 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05248 screenA101300Boundary05280 screenA101300Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5248 screenA101300Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05280_05312 : List CellEndpoint := [
  ⟨3614189,3889762⟩,
  ⟨3614091,3889670⟩,
  ⟨3613992,3889578⟩,
  ⟨3613894,3889486⟩,
  ⟨3613796,3889395⟩,
  ⟨3613698,3889303⟩,
  ⟨3613600,3889211⟩,
  ⟨3613501,3889119⟩,
  ⟨3613403,3889027⟩,
  ⟨3613305,3888935⟩,
  ⟨3613207,3888844⟩,
  ⟨3613109,3888752⟩,
  ⟨3613011,3888660⟩,
  ⟨3612913,3888568⟩,
  ⟨3612815,3888477⟩,
  ⟨3612717,3888385⟩,
  ⟨3612618,3888293⟩,
  ⟨3612520,3888202⟩,
  ⟨3612422,3888110⟩,
  ⟨3612324,3888018⟩,
  ⟨3612226,3887927⟩,
  ⟨3612129,3887835⟩,
  ⟨3612031,3887744⟩,
  ⟨3611933,3887652⟩,
  ⟨3611835,3887560⟩,
  ⟨3611737,3887469⟩,
  ⟨3611639,3887377⟩,
  ⟨3611541,3887286⟩,
  ⟨3611443,3887194⟩,
  ⟨3611345,3887103⟩,
  ⟨3611248,3887011⟩,
  ⟨3611150,3886920⟩
]

theorem screenA101300Block05280_05312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05280 screenA101300Boundary05312 screenA101300Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5280 screenA101300Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05312_05344 : List CellEndpoint := [
  ⟨3611052,3886828⟩,
  ⟨3610954,3886737⟩,
  ⟨3610857,3886646⟩,
  ⟨3610759,3886554⟩,
  ⟨3610661,3886463⟩,
  ⟨3610563,3886372⟩,
  ⟨3610466,3886280⟩,
  ⟨3610368,3886189⟩,
  ⟨3610270,3886098⟩,
  ⟨3610173,3886006⟩,
  ⟨3610075,3885915⟩,
  ⟨3609977,3885824⟩,
  ⟨3609880,3885732⟩,
  ⟨3609782,3885641⟩,
  ⟨3609685,3885550⟩,
  ⟨3609587,3885459⟩,
  ⟨3609490,3885368⟩,
  ⟨3609392,3885276⟩,
  ⟨3609295,3885185⟩,
  ⟨3609197,3885094⟩,
  ⟨3609100,3885003⟩,
  ⟨3609002,3884912⟩,
  ⟨3608905,3884821⟩,
  ⟨3608807,3884730⟩,
  ⟨3608710,3884638⟩,
  ⟨3608613,3884547⟩,
  ⟨3608515,3884456⟩,
  ⟨3608418,3884365⟩,
  ⟨3608321,3884274⟩,
  ⟨3608223,3884183⟩,
  ⟨3608126,3884092⟩,
  ⟨3608029,3884001⟩
]

theorem screenA101300Block05312_05344 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05312 screenA101300Boundary05344 screenA101300Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5312 screenA101300Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05344_05376 : List CellEndpoint := [
  ⟨3607931,3883910⟩,
  ⟨3607834,3883819⟩,
  ⟨3607737,3883729⟩,
  ⟨3607640,3883638⟩,
  ⟨3607542,3883547⟩,
  ⟨3607445,3883456⟩,
  ⟨3607348,3883365⟩,
  ⟨3607251,3883274⟩,
  ⟨3607154,3883183⟩,
  ⟨3607057,3883093⟩,
  ⟨3606959,3883002⟩,
  ⟨3606862,3882911⟩,
  ⟨3606765,3882820⟩,
  ⟨3606668,3882729⟩,
  ⟨3606571,3882639⟩,
  ⟨3606474,3882548⟩,
  ⟨3606377,3882457⟩,
  ⟨3606280,3882366⟩,
  ⟨3606183,3882276⟩,
  ⟨3606086,3882185⟩,
  ⟨3605989,3882094⟩,
  ⟨3605892,3882004⟩,
  ⟨3605795,3881913⟩,
  ⟨3605698,3881823⟩,
  ⟨3605601,3881732⟩,
  ⟨3605504,3881641⟩,
  ⟨3605408,3881551⟩,
  ⟨3605311,3881460⟩,
  ⟨3605214,3881370⟩,
  ⟨3605117,3881279⟩,
  ⟨3605020,3881189⟩,
  ⟨3604923,3881098⟩
]

theorem screenA101300Block05344_05376 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05344 screenA101300Boundary05376 screenA101300Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5344 screenA101300Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05376_05408 : List CellEndpoint := [
  ⟨3604827,3881008⟩,
  ⟨3604730,3880917⟩,
  ⟨3604633,3880827⟩,
  ⟨3604536,3880736⟩,
  ⟨3604440,3880646⟩,
  ⟨3604343,3880556⟩,
  ⟨3604246,3880465⟩,
  ⟨3604150,3880375⟩,
  ⟨3604053,3880285⟩,
  ⟨3603956,3880194⟩,
  ⟨3603860,3880104⟩,
  ⟨3603763,3880014⟩,
  ⟨3603667,3879923⟩,
  ⟨3603570,3879833⟩,
  ⟨3603473,3879743⟩,
  ⟨3603377,3879653⟩,
  ⟨3603280,3879562⟩,
  ⟨3603184,3879472⟩,
  ⟨3603087,3879382⟩,
  ⟨3602991,3879292⟩,
  ⟨3602894,3879201⟩,
  ⟨3602798,3879111⟩,
  ⟨3602701,3879021⟩,
  ⟨3602605,3878931⟩,
  ⟨3602509,3878841⟩,
  ⟨3602412,3878751⟩,
  ⟨3602316,3878661⟩,
  ⟨3602220,3878571⟩,
  ⟨3602123,3878481⟩,
  ⟨3602027,3878391⟩,
  ⟨3601931,3878301⟩,
  ⟨3601834,3878211⟩
]

theorem screenA101300Block05376_05408 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05376 screenA101300Boundary05408 screenA101300Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5376 screenA101300Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05408_05440 : List CellEndpoint := [
  ⟨3601738,3878121⟩,
  ⟨3601642,3878031⟩,
  ⟨3601545,3877941⟩,
  ⟨3601449,3877851⟩,
  ⟨3601353,3877761⟩,
  ⟨3601257,3877671⟩,
  ⟨3601161,3877581⟩,
  ⟨3601064,3877491⟩,
  ⟨3600968,3877401⟩,
  ⟨3600872,3877311⟩,
  ⟨3600776,3877221⟩,
  ⟨3600680,3877132⟩,
  ⟨3600584,3877042⟩,
  ⟨3600488,3876952⟩,
  ⟨3600392,3876862⟩,
  ⟨3600295,3876772⟩,
  ⟨3600199,3876683⟩,
  ⟨3600103,3876593⟩,
  ⟨3600007,3876503⟩,
  ⟨3599911,3876413⟩,
  ⟨3599815,3876324⟩,
  ⟨3599719,3876234⟩,
  ⟨3599624,3876144⟩,
  ⟨3599528,3876055⟩,
  ⟨3599432,3875965⟩,
  ⟨3599336,3875875⟩,
  ⟨3599240,3875786⟩,
  ⟨3599144,3875696⟩,
  ⟨3599048,3875607⟩,
  ⟨3598952,3875517⟩,
  ⟨3598856,3875427⟩,
  ⟨3598761,3875338⟩
]

theorem screenA101300Block05408_05440 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05408 screenA101300Boundary05440 screenA101300Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5408 screenA101300Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05440_05472 : List CellEndpoint := [
  ⟨3598665,3875248⟩,
  ⟨3598569,3875159⟩,
  ⟨3598473,3875069⟩,
  ⟨3598378,3874980⟩,
  ⟨3598282,3874890⟩,
  ⟨3598186,3874801⟩,
  ⟨3598090,3874711⟩,
  ⟨3597995,3874622⟩,
  ⟨3597899,3874533⟩,
  ⟨3597803,3874443⟩,
  ⟨3597708,3874354⟩,
  ⟨3597612,3874264⟩,
  ⟨3597516,3874175⟩,
  ⟨3597421,3874086⟩,
  ⟨3597325,3873996⟩,
  ⟨3597230,3873907⟩,
  ⟨3597134,3873818⟩,
  ⟨3597039,3873729⟩,
  ⟨3596943,3873639⟩,
  ⟨3596848,3873550⟩,
  ⟨3596752,3873461⟩,
  ⟨3596657,3873372⟩,
  ⟨3596561,3873282⟩,
  ⟨3596466,3873193⟩,
  ⟨3596370,3873104⟩,
  ⟨3596275,3873015⟩,
  ⟨3596179,3872926⟩,
  ⟨3596084,3872837⟩,
  ⟨3595989,3872747⟩,
  ⟨3595893,3872658⟩,
  ⟨3595798,3872569⟩,
  ⟨3595703,3872480⟩
]

theorem screenA101300Block05440_05472 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05440 screenA101300Boundary05472 screenA101300Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5440 screenA101300Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05472_05504 : List CellEndpoint := [
  ⟨3595607,3872391⟩,
  ⟨3595512,3872302⟩,
  ⟨3595417,3872213⟩,
  ⟨3595321,3872124⟩,
  ⟨3595226,3872035⟩,
  ⟨3595131,3871946⟩,
  ⟨3595036,3871857⟩,
  ⟨3594941,3871768⟩,
  ⟨3594845,3871679⟩,
  ⟨3594750,3871590⟩,
  ⟨3594655,3871501⟩,
  ⟨3594560,3871412⟩,
  ⟨3594465,3871323⟩,
  ⟨3594370,3871235⟩,
  ⟨3594275,3871146⟩,
  ⟨3594179,3871057⟩,
  ⟨3594084,3870968⟩,
  ⟨3593989,3870879⟩,
  ⟨3593894,3870790⟩,
  ⟨3593799,3870702⟩,
  ⟨3593704,3870613⟩,
  ⟨3593609,3870524⟩,
  ⟨3593514,3870435⟩,
  ⟨3593419,3870347⟩,
  ⟨3593324,3870258⟩,
  ⟨3593229,3870169⟩,
  ⟨3593134,3870081⟩,
  ⟨3593039,3869992⟩,
  ⟨3592945,3869903⟩,
  ⟨3592850,3869815⟩,
  ⟨3592755,3869726⟩,
  ⟨3592660,3869637⟩
]

theorem screenA101300Block05472_05504 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05472 screenA101300Boundary05504 screenA101300Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5472 screenA101300Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05504_05536 : List CellEndpoint := [
  ⟨3592565,3869549⟩,
  ⟨3592470,3869460⟩,
  ⟨3592376,3869372⟩,
  ⟨3592281,3869283⟩,
  ⟨3592186,3869194⟩,
  ⟨3592091,3869106⟩,
  ⟨3591996,3869017⟩,
  ⟨3591902,3868929⟩,
  ⟨3591807,3868840⟩,
  ⟨3591712,3868752⟩,
  ⟨3591618,3868663⟩,
  ⟨3591523,3868575⟩,
  ⟨3591428,3868487⟩,
  ⟨3591334,3868398⟩,
  ⟨3591239,3868310⟩,
  ⟨3591144,3868221⟩,
  ⟨3591050,3868133⟩,
  ⟨3590955,3868045⟩,
  ⟨3590861,3867956⟩,
  ⟨3590766,3867868⟩,
  ⟨3590672,3867780⟩,
  ⟨3590577,3867691⟩,
  ⟨3590482,3867603⟩,
  ⟨3590388,3867515⟩,
  ⟨3590293,3867426⟩,
  ⟨3590199,3867338⟩,
  ⟨3590105,3867250⟩,
  ⟨3590010,3867162⟩,
  ⟨3589916,3867074⟩,
  ⟨3589821,3866985⟩,
  ⟨3589727,3866897⟩,
  ⟨3589632,3866809⟩
]

theorem screenA101300Block05504_05536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05504 screenA101300Boundary05536 screenA101300Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5504 screenA101300Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05536_05568 : List CellEndpoint := [
  ⟨3589538,3866721⟩,
  ⟨3589444,3866633⟩,
  ⟨3589349,3866545⟩,
  ⟨3589255,3866456⟩,
  ⟨3589161,3866368⟩,
  ⟨3589066,3866280⟩,
  ⟨3588972,3866192⟩,
  ⟨3588878,3866104⟩,
  ⟨3588784,3866016⟩,
  ⟨3588689,3865928⟩,
  ⟨3588595,3865840⟩,
  ⟨3588501,3865752⟩,
  ⟨3588407,3865664⟩,
  ⟨3588313,3865576⟩,
  ⟨3588218,3865488⟩,
  ⟨3588124,3865400⟩,
  ⟨3588030,3865312⟩,
  ⟨3587936,3865224⟩,
  ⟨3587842,3865137⟩,
  ⟨3587748,3865049⟩,
  ⟨3587654,3864961⟩,
  ⟨3587560,3864873⟩,
  ⟨3587466,3864785⟩,
  ⟨3587372,3864697⟩,
  ⟨3587278,3864609⟩,
  ⟨3587184,3864522⟩,
  ⟨3587090,3864434⟩,
  ⟨3586996,3864346⟩,
  ⟨3586902,3864258⟩,
  ⟨3586808,3864171⟩,
  ⟨3586714,3864083⟩,
  ⟨3586620,3863995⟩
]

theorem screenA101300Block05536_05568 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05536 screenA101300Boundary05568 screenA101300Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5536 screenA101300Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05568_05600 : List CellEndpoint := [
  ⟨3586526,3863907⟩,
  ⟨3586432,3863820⟩,
  ⟨3586338,3863732⟩,
  ⟨3586244,3863644⟩,
  ⟨3586151,3863557⟩,
  ⟨3586057,3863469⟩,
  ⟨3585963,3863382⟩,
  ⟨3585869,3863294⟩,
  ⟨3585775,3863206⟩,
  ⟨3585682,3863119⟩,
  ⟨3585588,3863031⟩,
  ⟨3585494,3862944⟩,
  ⟨3585400,3862856⟩,
  ⟨3585307,3862769⟩,
  ⟨3585213,3862681⟩,
  ⟨3585119,3862594⟩,
  ⟨3585026,3862506⟩,
  ⟨3584932,3862419⟩,
  ⟨3584838,3862331⟩,
  ⟨3584745,3862244⟩,
  ⟨3584651,3862156⟩,
  ⟨3584558,3862069⟩,
  ⟨3584464,3861982⟩,
  ⟨3584370,3861894⟩,
  ⟨3584277,3861807⟩,
  ⟨3584183,3861719⟩,
  ⟨3584090,3861632⟩,
  ⟨3583996,3861545⟩,
  ⟨3583903,3861458⟩,
  ⟨3583809,3861370⟩,
  ⟨3583716,3861283⟩,
  ⟨3583622,3861196⟩
]

theorem screenA101300Block05568_05600 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05568 screenA101300Boundary05600 screenA101300Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5568 screenA101300Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05600_05632 : List CellEndpoint := [
  ⟨3583529,3861108⟩,
  ⟨3583435,3861021⟩,
  ⟨3583342,3860934⟩,
  ⟨3583249,3860847⟩,
  ⟨3583155,3860760⟩,
  ⟨3583062,3860672⟩,
  ⟨3582969,3860585⟩,
  ⟨3582875,3860498⟩,
  ⟨3582782,3860411⟩,
  ⟨3582689,3860324⟩,
  ⟨3582595,3860237⟩,
  ⟨3582502,3860150⟩,
  ⟨3582409,3860062⟩,
  ⟨3582315,3859975⟩,
  ⟨3582222,3859888⟩,
  ⟨3582129,3859801⟩,
  ⟨3582036,3859714⟩,
  ⟨3581943,3859627⟩,
  ⟨3581849,3859540⟩,
  ⟨3581756,3859453⟩,
  ⟨3581663,3859366⟩,
  ⟨3581570,3859279⟩,
  ⟨3581477,3859192⟩,
  ⟨3581384,3859105⟩,
  ⟨3581291,3859018⟩,
  ⟨3581198,3858931⟩,
  ⟨3581104,3858845⟩,
  ⟨3581011,3858758⟩,
  ⟨3580918,3858671⟩,
  ⟨3580825,3858584⟩,
  ⟨3580732,3858497⟩,
  ⟨3580639,3858410⟩
]

theorem screenA101300Block05600_05632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05600 screenA101300Boundary05632 screenA101300Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 5600 screenA101300Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows05120_05184 : List CellEndpoint := screenA101300Rows05120_05152++screenA101300Rows05152_05184
theorem screenA101300Block05120_05184 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05120 screenA101300Boundary05184 screenA101300Rows05120_05184 :=
  screenA101300Block05120_05152.append screenA101300Block05152_05184

def screenA101300Rows05184_05248 : List CellEndpoint := screenA101300Rows05184_05216++screenA101300Rows05216_05248
theorem screenA101300Block05184_05248 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05184 screenA101300Boundary05248 screenA101300Rows05184_05248 :=
  screenA101300Block05184_05216.append screenA101300Block05216_05248

def screenA101300Rows05120_05248 : List CellEndpoint := screenA101300Rows05120_05184++screenA101300Rows05184_05248
theorem screenA101300Block05120_05248 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05120 screenA101300Boundary05248 screenA101300Rows05120_05248 :=
  screenA101300Block05120_05184.append screenA101300Block05184_05248

def screenA101300Rows05248_05312 : List CellEndpoint := screenA101300Rows05248_05280++screenA101300Rows05280_05312
theorem screenA101300Block05248_05312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05248 screenA101300Boundary05312 screenA101300Rows05248_05312 :=
  screenA101300Block05248_05280.append screenA101300Block05280_05312

def screenA101300Rows05312_05376 : List CellEndpoint := screenA101300Rows05312_05344++screenA101300Rows05344_05376
theorem screenA101300Block05312_05376 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05312 screenA101300Boundary05376 screenA101300Rows05312_05376 :=
  screenA101300Block05312_05344.append screenA101300Block05344_05376

def screenA101300Rows05248_05376 : List CellEndpoint := screenA101300Rows05248_05312++screenA101300Rows05312_05376
theorem screenA101300Block05248_05376 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05248 screenA101300Boundary05376 screenA101300Rows05248_05376 :=
  screenA101300Block05248_05312.append screenA101300Block05312_05376

def screenA101300Rows05120_05376 : List CellEndpoint := screenA101300Rows05120_05248++screenA101300Rows05248_05376
theorem screenA101300Block05120_05376 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05120 screenA101300Boundary05376 screenA101300Rows05120_05376 :=
  screenA101300Block05120_05248.append screenA101300Block05248_05376

def screenA101300Rows05376_05440 : List CellEndpoint := screenA101300Rows05376_05408++screenA101300Rows05408_05440
theorem screenA101300Block05376_05440 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05376 screenA101300Boundary05440 screenA101300Rows05376_05440 :=
  screenA101300Block05376_05408.append screenA101300Block05408_05440

def screenA101300Rows05440_05504 : List CellEndpoint := screenA101300Rows05440_05472++screenA101300Rows05472_05504
theorem screenA101300Block05440_05504 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05440 screenA101300Boundary05504 screenA101300Rows05440_05504 :=
  screenA101300Block05440_05472.append screenA101300Block05472_05504

def screenA101300Rows05376_05504 : List CellEndpoint := screenA101300Rows05376_05440++screenA101300Rows05440_05504
theorem screenA101300Block05376_05504 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05376 screenA101300Boundary05504 screenA101300Rows05376_05504 :=
  screenA101300Block05376_05440.append screenA101300Block05440_05504

def screenA101300Rows05504_05568 : List CellEndpoint := screenA101300Rows05504_05536++screenA101300Rows05536_05568
theorem screenA101300Block05504_05568 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05504 screenA101300Boundary05568 screenA101300Rows05504_05568 :=
  screenA101300Block05504_05536.append screenA101300Block05536_05568

def screenA101300Rows05568_05632 : List CellEndpoint := screenA101300Rows05568_05600++screenA101300Rows05600_05632
theorem screenA101300Block05568_05632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05568 screenA101300Boundary05632 screenA101300Rows05568_05632 :=
  screenA101300Block05568_05600.append screenA101300Block05600_05632

def screenA101300Rows05504_05632 : List CellEndpoint := screenA101300Rows05504_05568++screenA101300Rows05568_05632
theorem screenA101300Block05504_05632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05504 screenA101300Boundary05632 screenA101300Rows05504_05632 :=
  screenA101300Block05504_05568.append screenA101300Block05568_05632

def screenA101300Rows05376_05632 : List CellEndpoint := screenA101300Rows05376_05504++screenA101300Rows05504_05632
theorem screenA101300Block05376_05632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05376 screenA101300Boundary05632 screenA101300Rows05376_05632 :=
  screenA101300Block05376_05504.append screenA101300Block05504_05632

def screenA101300Rows05120_05632 : List CellEndpoint := screenA101300Rows05120_05376++screenA101300Rows05376_05632
theorem screenA101300Block05120_05632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary05120 screenA101300Boundary05632 screenA101300Rows05120_05632 :=
  screenA101300Block05120_05376.append screenA101300Block05376_05632

end V8.RealModel.ScreenGrid
