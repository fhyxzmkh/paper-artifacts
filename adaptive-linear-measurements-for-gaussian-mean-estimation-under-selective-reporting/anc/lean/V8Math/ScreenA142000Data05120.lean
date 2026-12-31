import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows05120_05152 : List CellEndpoint := [
  ⟨3720877,3989777⟩,
  ⟨3720779,3989684⟩,
  ⟨3720680,3989592⟩,
  ⟨3720581,3989499⟩,
  ⟨3720483,3989406⟩,
  ⟨3720384,3989314⟩,
  ⟨3720285,3989221⟩,
  ⟨3720187,3989129⟩,
  ⟨3720088,3989036⟩,
  ⟨3719990,3988944⟩,
  ⟨3719891,3988851⟩,
  ⟨3719793,3988759⟩,
  ⟨3719694,3988666⟩,
  ⟨3719596,3988574⟩,
  ⟨3719497,3988481⟩,
  ⟨3719399,3988389⟩,
  ⟨3719300,3988296⟩,
  ⟨3719202,3988204⟩,
  ⟨3719103,3988112⟩,
  ⟨3719005,3988019⟩,
  ⟨3718907,3987927⟩,
  ⟨3718808,3987835⟩,
  ⟨3718710,3987742⟩,
  ⟨3718612,3987650⟩,
  ⟨3718513,3987558⟩,
  ⟨3718415,3987466⟩,
  ⟨3718317,3987373⟩,
  ⟨3718219,3987281⟩,
  ⟨3718120,3987189⟩,
  ⟨3718022,3987097⟩,
  ⟨3717924,3987004⟩,
  ⟨3717826,3986912⟩
]

theorem screenA142000Block05120_05152 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05120 screenA142000Boundary05152 screenA142000Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5120 screenA142000Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05152_05184 : List CellEndpoint := [
  ⟨3717728,3986820⟩,
  ⟨3717629,3986728⟩,
  ⟨3717531,3986636⟩,
  ⟨3717433,3986544⟩,
  ⟨3717335,3986452⟩,
  ⟨3717237,3986360⟩,
  ⟨3717139,3986268⟩,
  ⟨3717041,3986176⟩,
  ⟨3716943,3986084⟩,
  ⟨3716845,3985992⟩,
  ⟨3716747,3985900⟩,
  ⟨3716649,3985808⟩,
  ⟨3716551,3985716⟩,
  ⟨3716453,3985624⟩,
  ⟨3716355,3985532⟩,
  ⟨3716257,3985440⟩,
  ⟨3716159,3985348⟩,
  ⟨3716061,3985256⟩,
  ⟨3715963,3985164⟩,
  ⟨3715866,3985072⟩,
  ⟨3715768,3984981⟩,
  ⟨3715670,3984889⟩,
  ⟨3715572,3984797⟩,
  ⟨3715474,3984705⟩,
  ⟨3715377,3984613⟩,
  ⟨3715279,3984522⟩,
  ⟨3715181,3984430⟩,
  ⟨3715083,3984338⟩,
  ⟨3714986,3984246⟩,
  ⟨3714888,3984155⟩,
  ⟨3714790,3984063⟩,
  ⟨3714693,3983971⟩
]

theorem screenA142000Block05152_05184 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05152 screenA142000Boundary05184 screenA142000Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5152 screenA142000Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05184_05216 : List CellEndpoint := [
  ⟨3714595,3983880⟩,
  ⟨3714497,3983788⟩,
  ⟨3714400,3983697⟩,
  ⟨3714302,3983605⟩,
  ⟨3714205,3983513⟩,
  ⟨3714107,3983422⟩,
  ⟨3714010,3983330⟩,
  ⟨3713912,3983239⟩,
  ⟨3713815,3983147⟩,
  ⟨3713717,3983056⟩,
  ⟨3713620,3982964⟩,
  ⟨3713522,3982873⟩,
  ⟨3713425,3982781⟩,
  ⟨3713327,3982690⟩,
  ⟨3713230,3982598⟩,
  ⟨3713132,3982507⟩,
  ⟨3713035,3982416⟩,
  ⟨3712938,3982324⟩,
  ⟨3712840,3982233⟩,
  ⟨3712743,3982142⟩,
  ⟨3712646,3982050⟩,
  ⟨3712548,3981959⟩,
  ⟨3712451,3981868⟩,
  ⟨3712354,3981776⟩,
  ⟨3712257,3981685⟩,
  ⟨3712159,3981594⟩,
  ⟨3712062,3981503⟩,
  ⟨3711965,3981411⟩,
  ⟨3711868,3981320⟩,
  ⟨3711771,3981229⟩,
  ⟨3711674,3981138⟩,
  ⟨3711576,3981047⟩
]

theorem screenA142000Block05184_05216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05184 screenA142000Boundary05216 screenA142000Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5184 screenA142000Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05216_05248 : List CellEndpoint := [
  ⟨3711479,3980955⟩,
  ⟨3711382,3980864⟩,
  ⟨3711285,3980773⟩,
  ⟨3711188,3980682⟩,
  ⟨3711091,3980591⟩,
  ⟨3710994,3980500⟩,
  ⟨3710897,3980409⟩,
  ⟨3710800,3980318⟩,
  ⟨3710703,3980227⟩,
  ⟨3710606,3980136⟩,
  ⟨3710509,3980045⟩,
  ⟨3710412,3979954⟩,
  ⟨3710315,3979863⟩,
  ⟨3710218,3979772⟩,
  ⟨3710121,3979681⟩,
  ⟨3710024,3979590⟩,
  ⟨3709928,3979499⟩,
  ⟨3709831,3979408⟩,
  ⟨3709734,3979318⟩,
  ⟨3709637,3979227⟩,
  ⟨3709540,3979136⟩,
  ⟨3709444,3979045⟩,
  ⟨3709347,3978954⟩,
  ⟨3709250,3978864⟩,
  ⟨3709153,3978773⟩,
  ⟨3709057,3978682⟩,
  ⟨3708960,3978591⟩,
  ⟨3708863,3978501⟩,
  ⟨3708767,3978410⟩,
  ⟨3708670,3978319⟩,
  ⟨3708573,3978229⟩,
  ⟨3708477,3978138⟩
]

theorem screenA142000Block05216_05248 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05216 screenA142000Boundary05248 screenA142000Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5216 screenA142000Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05248_05280 : List CellEndpoint := [
  ⟨3708380,3978047⟩,
  ⟨3708284,3977957⟩,
  ⟨3708187,3977866⟩,
  ⟨3708090,3977775⟩,
  ⟨3707994,3977685⟩,
  ⟨3707897,3977594⟩,
  ⟨3707801,3977504⟩,
  ⟨3707704,3977413⟩,
  ⟨3707608,3977323⟩,
  ⟨3707511,3977232⟩,
  ⟨3707415,3977142⟩,
  ⟨3707319,3977051⟩,
  ⟨3707222,3976961⟩,
  ⟨3707126,3976870⟩,
  ⟨3707029,3976780⟩,
  ⟨3706933,3976689⟩,
  ⟨3706837,3976599⟩,
  ⟨3706740,3976509⟩,
  ⟨3706644,3976418⟩,
  ⟨3706548,3976328⟩,
  ⟨3706451,3976238⟩,
  ⟨3706355,3976147⟩,
  ⟨3706259,3976057⟩,
  ⟨3706163,3975967⟩,
  ⟨3706067,3975876⟩,
  ⟨3705970,3975786⟩,
  ⟨3705874,3975696⟩,
  ⟨3705778,3975606⟩,
  ⟨3705682,3975515⟩,
  ⟨3705586,3975425⟩,
  ⟨3705490,3975335⟩,
  ⟨3705394,3975245⟩
]

theorem screenA142000Block05248_05280 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05248 screenA142000Boundary05280 screenA142000Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5248 screenA142000Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05280_05312 : List CellEndpoint := [
  ⟨3705297,3975155⟩,
  ⟨3705201,3975065⟩,
  ⟨3705105,3974974⟩,
  ⟨3705009,3974884⟩,
  ⟨3704913,3974794⟩,
  ⟨3704817,3974704⟩,
  ⟨3704721,3974614⟩,
  ⟨3704625,3974524⟩,
  ⟨3704529,3974434⟩,
  ⟨3704433,3974344⟩,
  ⟨3704337,3974254⟩,
  ⟨3704242,3974164⟩,
  ⟨3704146,3974074⟩,
  ⟨3704050,3973984⟩,
  ⟨3703954,3973894⟩,
  ⟨3703858,3973804⟩,
  ⟨3703762,3973714⟩,
  ⟨3703666,3973624⟩,
  ⟨3703571,3973535⟩,
  ⟨3703475,3973445⟩,
  ⟨3703379,3973355⟩,
  ⟨3703283,3973265⟩,
  ⟨3703188,3973175⟩,
  ⟨3703092,3973085⟩,
  ⟨3702996,3972996⟩,
  ⟨3702900,3972906⟩,
  ⟨3702805,3972816⟩,
  ⟨3702709,3972726⟩,
  ⟨3702613,3972637⟩,
  ⟨3702518,3972547⟩,
  ⟨3702422,3972457⟩,
  ⟨3702327,3972367⟩
]

theorem screenA142000Block05280_05312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05280 screenA142000Boundary05312 screenA142000Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5280 screenA142000Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05312_05344 : List CellEndpoint := [
  ⟨3702231,3972278⟩,
  ⟨3702135,3972188⟩,
  ⟨3702040,3972098⟩,
  ⟨3701944,3972009⟩,
  ⟨3701849,3971919⟩,
  ⟨3701753,3971830⟩,
  ⟨3701658,3971740⟩,
  ⟨3701562,3971651⟩,
  ⟨3701467,3971561⟩,
  ⟨3701372,3971471⟩,
  ⟨3701276,3971382⟩,
  ⟨3701181,3971292⟩,
  ⟨3701085,3971203⟩,
  ⟨3700990,3971113⟩,
  ⟨3700895,3971024⟩,
  ⟨3700799,3970935⟩,
  ⟨3700704,3970845⟩,
  ⟨3700609,3970756⟩,
  ⟨3700513,3970666⟩,
  ⟨3700418,3970577⟩,
  ⟨3700323,3970488⟩,
  ⟨3700227,3970398⟩,
  ⟨3700132,3970309⟩,
  ⟨3700037,3970220⟩,
  ⟨3699942,3970130⟩,
  ⟨3699847,3970041⟩,
  ⟨3699751,3969952⟩,
  ⟨3699656,3969862⟩,
  ⟨3699561,3969773⟩,
  ⟨3699466,3969684⟩,
  ⟨3699371,3969595⟩,
  ⟨3699276,3969505⟩
]

theorem screenA142000Block05312_05344 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05312 screenA142000Boundary05344 screenA142000Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5312 screenA142000Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05344_05376 : List CellEndpoint := [
  ⟨3699181,3969416⟩,
  ⟨3699086,3969327⟩,
  ⟨3698990,3969238⟩,
  ⟨3698895,3969149⟩,
  ⟨3698800,3969060⟩,
  ⟨3698705,3968971⟩,
  ⟨3698610,3968881⟩,
  ⟨3698515,3968792⟩,
  ⟨3698420,3968703⟩,
  ⟨3698326,3968614⟩,
  ⟨3698231,3968525⟩,
  ⟨3698136,3968436⟩,
  ⟨3698041,3968347⟩,
  ⟨3697946,3968258⟩,
  ⟨3697851,3968169⟩,
  ⟨3697756,3968080⟩,
  ⟨3697661,3967991⟩,
  ⟨3697567,3967902⟩,
  ⟨3697472,3967813⟩,
  ⟨3697377,3967725⟩,
  ⟨3697282,3967636⟩,
  ⟨3697187,3967547⟩,
  ⟨3697093,3967458⟩,
  ⟨3696998,3967369⟩,
  ⟨3696903,3967280⟩,
  ⟨3696809,3967191⟩,
  ⟨3696714,3967103⟩,
  ⟨3696619,3967014⟩,
  ⟨3696525,3966925⟩,
  ⟨3696430,3966836⟩,
  ⟨3696335,3966747⟩,
  ⟨3696241,3966659⟩
]

theorem screenA142000Block05344_05376 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05344 screenA142000Boundary05376 screenA142000Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5344 screenA142000Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05376_05408 : List CellEndpoint := [
  ⟨3696146,3966570⟩,
  ⟨3696051,3966481⟩,
  ⟨3695957,3966393⟩,
  ⟨3695862,3966304⟩,
  ⟨3695768,3966215⟩,
  ⟨3695673,3966127⟩,
  ⟨3695579,3966038⟩,
  ⟨3695484,3965949⟩,
  ⟨3695390,3965861⟩,
  ⟨3695295,3965772⟩,
  ⟨3695201,3965684⟩,
  ⟨3695107,3965595⟩,
  ⟨3695012,3965507⟩,
  ⟨3694918,3965418⟩,
  ⟨3694823,3965330⟩,
  ⟨3694729,3965241⟩,
  ⟨3694635,3965153⟩,
  ⟨3694540,3965064⟩,
  ⟨3694446,3964976⟩,
  ⟨3694352,3964887⟩,
  ⟨3694258,3964799⟩,
  ⟨3694163,3964710⟩,
  ⟨3694069,3964622⟩,
  ⟨3693975,3964534⟩,
  ⟨3693881,3964445⟩,
  ⟨3693786,3964357⟩,
  ⟨3693692,3964269⟩,
  ⟨3693598,3964180⟩,
  ⟨3693504,3964092⟩,
  ⟨3693410,3964004⟩,
  ⟨3693316,3963915⟩,
  ⟨3693221,3963827⟩
]

theorem screenA142000Block05376_05408 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05376 screenA142000Boundary05408 screenA142000Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5376 screenA142000Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05408_05440 : List CellEndpoint := [
  ⟨3693127,3963739⟩,
  ⟨3693033,3963651⟩,
  ⟨3692939,3963562⟩,
  ⟨3692845,3963474⟩,
  ⟨3692751,3963386⟩,
  ⟨3692657,3963298⟩,
  ⟨3692563,3963210⟩,
  ⟨3692469,3963122⟩,
  ⟨3692375,3963033⟩,
  ⟨3692281,3962945⟩,
  ⟨3692187,3962857⟩,
  ⟨3692093,3962769⟩,
  ⟨3691999,3962681⟩,
  ⟨3691905,3962593⟩,
  ⟨3691811,3962505⟩,
  ⟨3691718,3962417⟩,
  ⟨3691624,3962329⟩,
  ⟨3691530,3962241⟩,
  ⟨3691436,3962153⟩,
  ⟨3691342,3962065⟩,
  ⟨3691248,3961977⟩,
  ⟨3691155,3961889⟩,
  ⟨3691061,3961801⟩,
  ⟨3690967,3961713⟩,
  ⟨3690873,3961625⟩,
  ⟨3690780,3961537⟩,
  ⟨3690686,3961449⟩,
  ⟨3690592,3961362⟩,
  ⟨3690499,3961274⟩,
  ⟨3690405,3961186⟩,
  ⟨3690311,3961098⟩,
  ⟨3690218,3961010⟩
]

theorem screenA142000Block05408_05440 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05408 screenA142000Boundary05440 screenA142000Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5408 screenA142000Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05440_05472 : List CellEndpoint := [
  ⟨3690124,3960923⟩,
  ⟨3690030,3960835⟩,
  ⟨3689937,3960747⟩,
  ⟨3689843,3960659⟩,
  ⟨3689750,3960572⟩,
  ⟨3689656,3960484⟩,
  ⟨3689563,3960396⟩,
  ⟨3689469,3960308⟩,
  ⟨3689376,3960221⟩,
  ⟨3689282,3960133⟩,
  ⟨3689189,3960045⟩,
  ⟨3689095,3959958⟩,
  ⟨3689002,3959870⟩,
  ⟨3688908,3959783⟩,
  ⟨3688815,3959695⟩,
  ⟨3688721,3959607⟩,
  ⟨3688628,3959520⟩,
  ⟨3688535,3959432⟩,
  ⟨3688441,3959345⟩,
  ⟨3688348,3959257⟩,
  ⟨3688255,3959170⟩,
  ⟨3688161,3959082⟩,
  ⟨3688068,3958995⟩,
  ⟨3687975,3958907⟩,
  ⟨3687882,3958820⟩,
  ⟨3687788,3958733⟩,
  ⟨3687695,3958645⟩,
  ⟨3687602,3958558⟩,
  ⟨3687509,3958470⟩,
  ⟨3687415,3958383⟩,
  ⟨3687322,3958296⟩,
  ⟨3687229,3958208⟩
]

theorem screenA142000Block05440_05472 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05440 screenA142000Boundary05472 screenA142000Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5440 screenA142000Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05472_05504 : List CellEndpoint := [
  ⟨3687136,3958121⟩,
  ⟨3687043,3958034⟩,
  ⟨3686950,3957946⟩,
  ⟨3686857,3957859⟩,
  ⟨3686764,3957772⟩,
  ⟨3686670,3957685⟩,
  ⟨3686577,3957597⟩,
  ⟨3686484,3957510⟩,
  ⟨3686391,3957423⟩,
  ⟨3686298,3957336⟩,
  ⟨3686205,3957248⟩,
  ⟨3686112,3957161⟩,
  ⟨3686019,3957074⟩,
  ⟨3685926,3956987⟩,
  ⟨3685833,3956900⟩,
  ⟨3685741,3956813⟩,
  ⟨3685648,3956726⟩,
  ⟨3685555,3956639⟩,
  ⟨3685462,3956552⟩,
  ⟨3685369,3956464⟩,
  ⟨3685276,3956377⟩,
  ⟨3685183,3956290⟩,
  ⟨3685091,3956203⟩,
  ⟨3684998,3956116⟩,
  ⟨3684905,3956029⟩,
  ⟨3684812,3955942⟩,
  ⟨3684719,3955855⟩,
  ⟨3684627,3955769⟩,
  ⟨3684534,3955682⟩,
  ⟨3684441,3955595⟩,
  ⟨3684349,3955508⟩,
  ⟨3684256,3955421⟩
]

theorem screenA142000Block05472_05504 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05472 screenA142000Boundary05504 screenA142000Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5472 screenA142000Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05504_05536 : List CellEndpoint := [
  ⟨3684163,3955334⟩,
  ⟨3684071,3955247⟩,
  ⟨3683978,3955160⟩,
  ⟨3683885,3955073⟩,
  ⟨3683793,3954987⟩,
  ⟨3683700,3954900⟩,
  ⟨3683607,3954813⟩,
  ⟨3683515,3954726⟩,
  ⟨3683422,3954639⟩,
  ⟨3683330,3954553⟩,
  ⟨3683237,3954466⟩,
  ⟨3683145,3954379⟩,
  ⟨3683052,3954293⟩,
  ⟨3682960,3954206⟩,
  ⟨3682867,3954119⟩,
  ⟨3682775,3954033⟩,
  ⟨3682682,3953946⟩,
  ⟨3682590,3953859⟩,
  ⟨3682498,3953773⟩,
  ⟨3682405,3953686⟩,
  ⟨3682313,3953599⟩,
  ⟨3682220,3953513⟩,
  ⟨3682128,3953426⟩,
  ⟨3682036,3953340⟩,
  ⟨3681943,3953253⟩,
  ⟨3681851,3953167⟩,
  ⟨3681759,3953080⟩,
  ⟨3681667,3952994⟩,
  ⟨3681574,3952907⟩,
  ⟨3681482,3952821⟩,
  ⟨3681390,3952734⟩,
  ⟨3681298,3952648⟩
]

theorem screenA142000Block05504_05536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05504 screenA142000Boundary05536 screenA142000Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5504 screenA142000Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05536_05568 : List CellEndpoint := [
  ⟨3681205,3952561⟩,
  ⟨3681113,3952475⟩,
  ⟨3681021,3952389⟩,
  ⟨3680929,3952302⟩,
  ⟨3680837,3952216⟩,
  ⟨3680745,3952129⟩,
  ⟨3680652,3952043⟩,
  ⟨3680560,3951957⟩,
  ⟨3680468,3951870⟩,
  ⟨3680376,3951784⟩,
  ⟨3680284,3951698⟩,
  ⟨3680192,3951612⟩,
  ⟨3680100,3951525⟩,
  ⟨3680008,3951439⟩,
  ⟨3679916,3951353⟩,
  ⟨3679824,3951267⟩,
  ⟨3679732,3951180⟩,
  ⟨3679640,3951094⟩,
  ⟨3679548,3951008⟩,
  ⟨3679456,3950922⟩,
  ⟨3679364,3950836⟩,
  ⟨3679272,3950750⟩,
  ⟨3679180,3950664⟩,
  ⟨3679089,3950577⟩,
  ⟨3678997,3950491⟩,
  ⟨3678905,3950405⟩,
  ⟨3678813,3950319⟩,
  ⟨3678721,3950233⟩,
  ⟨3678629,3950147⟩,
  ⟨3678538,3950061⟩,
  ⟨3678446,3949975⟩,
  ⟨3678354,3949889⟩
]

theorem screenA142000Block05536_05568 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05536 screenA142000Boundary05568 screenA142000Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5536 screenA142000Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05568_05600 : List CellEndpoint := [
  ⟨3678262,3949803⟩,
  ⟨3678171,3949717⟩,
  ⟨3678079,3949631⟩,
  ⟨3677987,3949545⟩,
  ⟨3677895,3949459⟩,
  ⟨3677804,3949373⟩,
  ⟨3677712,3949287⟩,
  ⟨3677620,3949202⟩,
  ⟨3677529,3949116⟩,
  ⟨3677437,3949030⟩,
  ⟨3677346,3948944⟩,
  ⟨3677254,3948858⟩,
  ⟨3677162,3948772⟩,
  ⟨3677071,3948686⟩,
  ⟨3676979,3948601⟩,
  ⟨3676888,3948515⟩,
  ⟨3676796,3948429⟩,
  ⟨3676705,3948343⟩,
  ⟨3676613,3948258⟩,
  ⟨3676522,3948172⟩,
  ⟨3676430,3948086⟩,
  ⟨3676339,3948001⟩,
  ⟨3676247,3947915⟩,
  ⟨3676156,3947829⟩,
  ⟨3676065,3947744⟩,
  ⟨3675973,3947658⟩,
  ⟨3675882,3947572⟩,
  ⟨3675791,3947487⟩,
  ⟨3675699,3947401⟩,
  ⟨3675608,3947315⟩,
  ⟨3675517,3947230⟩,
  ⟨3675425,3947144⟩
]

theorem screenA142000Block05568_05600 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05568 screenA142000Boundary05600 screenA142000Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5568 screenA142000Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05600_05632 : List CellEndpoint := [
  ⟨3675334,3947059⟩,
  ⟨3675243,3946973⟩,
  ⟨3675151,3946888⟩,
  ⟨3675060,3946802⟩,
  ⟨3674969,3946717⟩,
  ⟨3674878,3946631⟩,
  ⟨3674786,3946546⟩,
  ⟨3674695,3946460⟩,
  ⟨3674604,3946375⟩,
  ⟨3674513,3946289⟩,
  ⟨3674422,3946204⟩,
  ⟨3674331,3946119⟩,
  ⟨3674240,3946033⟩,
  ⟨3674148,3945948⟩,
  ⟨3674057,3945863⟩,
  ⟨3673966,3945777⟩,
  ⟨3673875,3945692⟩,
  ⟨3673784,3945607⟩,
  ⟨3673693,3945521⟩,
  ⟨3673602,3945436⟩,
  ⟨3673511,3945351⟩,
  ⟨3673420,3945265⟩,
  ⟨3673329,3945180⟩,
  ⟨3673238,3945095⟩,
  ⟨3673147,3945010⟩,
  ⟨3673056,3944925⟩,
  ⟨3672965,3944839⟩,
  ⟨3672874,3944754⟩,
  ⟨3672784,3944669⟩,
  ⟨3672693,3944584⟩,
  ⟨3672602,3944499⟩,
  ⟨3672511,3944414⟩
]

theorem screenA142000Block05600_05632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05600 screenA142000Boundary05632 screenA142000Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5600 screenA142000Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05120_05184 : List CellEndpoint := screenA142000Rows05120_05152++screenA142000Rows05152_05184
theorem screenA142000Block05120_05184 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05120 screenA142000Boundary05184 screenA142000Rows05120_05184 :=
  screenA142000Block05120_05152.append screenA142000Block05152_05184

def screenA142000Rows05184_05248 : List CellEndpoint := screenA142000Rows05184_05216++screenA142000Rows05216_05248
theorem screenA142000Block05184_05248 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05184 screenA142000Boundary05248 screenA142000Rows05184_05248 :=
  screenA142000Block05184_05216.append screenA142000Block05216_05248

def screenA142000Rows05120_05248 : List CellEndpoint := screenA142000Rows05120_05184++screenA142000Rows05184_05248
theorem screenA142000Block05120_05248 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05120 screenA142000Boundary05248 screenA142000Rows05120_05248 :=
  screenA142000Block05120_05184.append screenA142000Block05184_05248

def screenA142000Rows05248_05312 : List CellEndpoint := screenA142000Rows05248_05280++screenA142000Rows05280_05312
theorem screenA142000Block05248_05312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05248 screenA142000Boundary05312 screenA142000Rows05248_05312 :=
  screenA142000Block05248_05280.append screenA142000Block05280_05312

def screenA142000Rows05312_05376 : List CellEndpoint := screenA142000Rows05312_05344++screenA142000Rows05344_05376
theorem screenA142000Block05312_05376 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05312 screenA142000Boundary05376 screenA142000Rows05312_05376 :=
  screenA142000Block05312_05344.append screenA142000Block05344_05376

def screenA142000Rows05248_05376 : List CellEndpoint := screenA142000Rows05248_05312++screenA142000Rows05312_05376
theorem screenA142000Block05248_05376 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05248 screenA142000Boundary05376 screenA142000Rows05248_05376 :=
  screenA142000Block05248_05312.append screenA142000Block05312_05376

def screenA142000Rows05120_05376 : List CellEndpoint := screenA142000Rows05120_05248++screenA142000Rows05248_05376
theorem screenA142000Block05120_05376 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05120 screenA142000Boundary05376 screenA142000Rows05120_05376 :=
  screenA142000Block05120_05248.append screenA142000Block05248_05376

def screenA142000Rows05376_05440 : List CellEndpoint := screenA142000Rows05376_05408++screenA142000Rows05408_05440
theorem screenA142000Block05376_05440 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05376 screenA142000Boundary05440 screenA142000Rows05376_05440 :=
  screenA142000Block05376_05408.append screenA142000Block05408_05440

def screenA142000Rows05440_05504 : List CellEndpoint := screenA142000Rows05440_05472++screenA142000Rows05472_05504
theorem screenA142000Block05440_05504 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05440 screenA142000Boundary05504 screenA142000Rows05440_05504 :=
  screenA142000Block05440_05472.append screenA142000Block05472_05504

def screenA142000Rows05376_05504 : List CellEndpoint := screenA142000Rows05376_05440++screenA142000Rows05440_05504
theorem screenA142000Block05376_05504 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05376 screenA142000Boundary05504 screenA142000Rows05376_05504 :=
  screenA142000Block05376_05440.append screenA142000Block05440_05504

def screenA142000Rows05504_05568 : List CellEndpoint := screenA142000Rows05504_05536++screenA142000Rows05536_05568
theorem screenA142000Block05504_05568 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05504 screenA142000Boundary05568 screenA142000Rows05504_05568 :=
  screenA142000Block05504_05536.append screenA142000Block05536_05568

def screenA142000Rows05568_05632 : List CellEndpoint := screenA142000Rows05568_05600++screenA142000Rows05600_05632
theorem screenA142000Block05568_05632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05568 screenA142000Boundary05632 screenA142000Rows05568_05632 :=
  screenA142000Block05568_05600.append screenA142000Block05600_05632

def screenA142000Rows05504_05632 : List CellEndpoint := screenA142000Rows05504_05568++screenA142000Rows05568_05632
theorem screenA142000Block05504_05632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05504 screenA142000Boundary05632 screenA142000Rows05504_05632 :=
  screenA142000Block05504_05568.append screenA142000Block05568_05632

def screenA142000Rows05376_05632 : List CellEndpoint := screenA142000Rows05376_05504++screenA142000Rows05504_05632
theorem screenA142000Block05376_05632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05376 screenA142000Boundary05632 screenA142000Rows05376_05632 :=
  screenA142000Block05376_05504.append screenA142000Block05504_05632

def screenA142000Rows05120_05632 : List CellEndpoint := screenA142000Rows05120_05376++screenA142000Rows05376_05632
theorem screenA142000Block05120_05632 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05120 screenA142000Boundary05632 screenA142000Rows05120_05632 :=
  screenA142000Block05120_05376.append screenA142000Block05376_05632

end V8.RealModel.ScreenGrid
