import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows05120_05152 : List CellEndpoint := [
  ⟨3708765,3978411⟩,
  ⟨3708666,3978318⟩,
  ⟨3708567,3978225⟩,
  ⟨3708468,3978132⟩,
  ⟨3708369,3978039⟩,
  ⟨3708271,3977947⟩,
  ⟨3708172,3977854⟩,
  ⟨3708073,3977761⟩,
  ⟨3707974,3977668⟩,
  ⟨3707875,3977575⟩,
  ⟨3707776,3977483⟩,
  ⟨3707677,3977390⟩,
  ⟨3707579,3977297⟩,
  ⟨3707480,3977205⟩,
  ⟨3707381,3977112⟩,
  ⟨3707282,3977019⟩,
  ⟨3707184,3976927⟩,
  ⟨3707085,3976834⟩,
  ⟨3706986,3976741⟩,
  ⟨3706887,3976649⟩,
  ⟨3706789,3976556⟩,
  ⟨3706690,3976464⟩,
  ⟨3706592,3976371⟩,
  ⟨3706493,3976279⟩,
  ⟨3706394,3976186⟩,
  ⟨3706296,3976094⟩,
  ⟨3706197,3976001⟩,
  ⟨3706099,3975909⟩,
  ⟨3706000,3975816⟩,
  ⟨3705902,3975724⟩,
  ⟨3705803,3975631⟩,
  ⟨3705705,3975539⟩
]

theorem screenA135500Block05120_05152 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05120 screenA135500Boundary05152 screenA135500Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5120 screenA135500Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05152_05184 : List CellEndpoint := [
  ⟨3705606,3975447⟩,
  ⟨3705508,3975354⟩,
  ⟨3705409,3975262⟩,
  ⟨3705311,3975169⟩,
  ⟨3705212,3975077⟩,
  ⟨3705114,3974985⟩,
  ⟨3705016,3974893⟩,
  ⟨3704917,3974800⟩,
  ⟨3704819,3974708⟩,
  ⟨3704721,3974616⟩,
  ⟨3704622,3974524⟩,
  ⟨3704524,3974431⟩,
  ⟨3704426,3974339⟩,
  ⟨3704328,3974247⟩,
  ⟨3704229,3974155⟩,
  ⟨3704131,3974063⟩,
  ⟨3704033,3973970⟩,
  ⟨3703935,3973878⟩,
  ⟨3703837,3973786⟩,
  ⟨3703738,3973694⟩,
  ⟨3703640,3973602⟩,
  ⟨3703542,3973510⟩,
  ⟨3703444,3973418⟩,
  ⟨3703346,3973326⟩,
  ⟨3703248,3973234⟩,
  ⟨3703150,3973142⟩,
  ⟨3703052,3973050⟩,
  ⟨3702954,3972958⟩,
  ⟨3702856,3972866⟩,
  ⟨3702758,3972774⟩,
  ⟨3702660,3972682⟩,
  ⟨3702562,3972590⟩
]

theorem screenA135500Block05152_05184 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05152 screenA135500Boundary05184 screenA135500Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5152 screenA135500Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05184_05216 : List CellEndpoint := [
  ⟨3702464,3972499⟩,
  ⟨3702366,3972407⟩,
  ⟨3702268,3972315⟩,
  ⟨3702170,3972223⟩,
  ⟨3702072,3972131⟩,
  ⟨3701975,3972039⟩,
  ⟨3701877,3971948⟩,
  ⟨3701779,3971856⟩,
  ⟨3701681,3971764⟩,
  ⟨3701583,3971672⟩,
  ⟨3701486,3971581⟩,
  ⟨3701388,3971489⟩,
  ⟨3701290,3971397⟩,
  ⟨3701192,3971306⟩,
  ⟨3701095,3971214⟩,
  ⟨3700997,3971122⟩,
  ⟨3700899,3971031⟩,
  ⟨3700802,3970939⟩,
  ⟨3700704,3970847⟩,
  ⟨3700606,3970756⟩,
  ⟨3700509,3970664⟩,
  ⟨3700411,3970573⟩,
  ⟨3700314,3970481⟩,
  ⟨3700216,3970390⟩,
  ⟨3700118,3970298⟩,
  ⟨3700021,3970207⟩,
  ⟨3699923,3970115⟩,
  ⟨3699826,3970024⟩,
  ⟨3699728,3969932⟩,
  ⟨3699631,3969841⟩,
  ⟨3699533,3969749⟩,
  ⟨3699436,3969658⟩
]

theorem screenA135500Block05184_05216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05184 screenA135500Boundary05216 screenA135500Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5184 screenA135500Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05216_05248 : List CellEndpoint := [
  ⟨3699339,3969567⟩,
  ⟨3699241,3969475⟩,
  ⟨3699144,3969384⟩,
  ⟨3699047,3969293⟩,
  ⟨3698949,3969201⟩,
  ⟨3698852,3969110⟩,
  ⟨3698755,3969019⟩,
  ⟨3698657,3968928⟩,
  ⟨3698560,3968836⟩,
  ⟨3698463,3968745⟩,
  ⟨3698365,3968654⟩,
  ⟨3698268,3968563⟩,
  ⟨3698171,3968471⟩,
  ⟨3698074,3968380⟩,
  ⟨3697977,3968289⟩,
  ⟨3697879,3968198⟩,
  ⟨3697782,3968107⟩,
  ⟨3697685,3968016⟩,
  ⟨3697588,3967925⟩,
  ⟨3697491,3967834⟩,
  ⟨3697394,3967742⟩,
  ⟨3697297,3967651⟩,
  ⟨3697200,3967560⟩,
  ⟨3697103,3967469⟩,
  ⟨3697006,3967378⟩,
  ⟨3696909,3967287⟩,
  ⟨3696812,3967196⟩,
  ⟨3696715,3967105⟩,
  ⟨3696618,3967014⟩,
  ⟨3696521,3966924⟩,
  ⟨3696424,3966833⟩,
  ⟨3696327,3966742⟩
]

theorem screenA135500Block05216_05248 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05216 screenA135500Boundary05248 screenA135500Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5216 screenA135500Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05248_05280 : List CellEndpoint := [
  ⟨3696230,3966651⟩,
  ⟨3696133,3966560⟩,
  ⟨3696036,3966469⟩,
  ⟨3695939,3966378⟩,
  ⟨3695843,3966288⟩,
  ⟨3695746,3966197⟩,
  ⟨3695649,3966106⟩,
  ⟨3695552,3966015⟩,
  ⟨3695455,3965924⟩,
  ⟨3695359,3965834⟩,
  ⟨3695262,3965743⟩,
  ⟨3695165,3965652⟩,
  ⟨3695069,3965562⟩,
  ⟨3694972,3965471⟩,
  ⟨3694875,3965380⟩,
  ⟨3694779,3965290⟩,
  ⟨3694682,3965199⟩,
  ⟨3694585,3965108⟩,
  ⟨3694489,3965018⟩,
  ⟨3694392,3964927⟩,
  ⟨3694295,3964837⟩,
  ⟨3694199,3964746⟩,
  ⟨3694102,3964655⟩,
  ⟨3694006,3964565⟩,
  ⟨3693909,3964474⟩,
  ⟨3693813,3964384⟩,
  ⟨3693716,3964293⟩,
  ⟨3693620,3964203⟩,
  ⟨3693523,3964113⟩,
  ⟨3693427,3964022⟩,
  ⟨3693331,3963932⟩,
  ⟨3693234,3963841⟩
]

theorem screenA135500Block05248_05280 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05248 screenA135500Boundary05280 screenA135500Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5248 screenA135500Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05280_05312 : List CellEndpoint := [
  ⟨3693138,3963751⟩,
  ⟨3693042,3963661⟩,
  ⟨3692945,3963570⟩,
  ⟨3692849,3963480⟩,
  ⟨3692753,3963389⟩,
  ⟨3692656,3963299⟩,
  ⟨3692560,3963209⟩,
  ⟨3692464,3963119⟩,
  ⟨3692367,3963028⟩,
  ⟨3692271,3962938⟩,
  ⟨3692175,3962848⟩,
  ⟨3692079,3962758⟩,
  ⟨3691983,3962667⟩,
  ⟨3691886,3962577⟩,
  ⟨3691790,3962487⟩,
  ⟨3691694,3962397⟩,
  ⟨3691598,3962307⟩,
  ⟨3691502,3962217⟩,
  ⟨3691406,3962127⟩,
  ⟨3691310,3962036⟩,
  ⟨3691214,3961946⟩,
  ⟨3691118,3961856⟩,
  ⟨3691021,3961766⟩,
  ⟨3690925,3961676⟩,
  ⟨3690829,3961586⟩,
  ⟨3690733,3961496⟩,
  ⟨3690637,3961406⟩,
  ⟨3690542,3961316⟩,
  ⟨3690446,3961226⟩,
  ⟨3690350,3961136⟩,
  ⟨3690254,3961046⟩,
  ⟨3690158,3960956⟩
]

theorem screenA135500Block05280_05312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05280 screenA135500Boundary05312 screenA135500Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5280 screenA135500Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05312_05344 : List CellEndpoint := [
  ⟨3690062,3960867⟩,
  ⟨3689966,3960777⟩,
  ⟨3689870,3960687⟩,
  ⟨3689774,3960597⟩,
  ⟨3689679,3960507⟩,
  ⟨3689583,3960417⟩,
  ⟨3689487,3960327⟩,
  ⟨3689391,3960238⟩,
  ⟨3689295,3960148⟩,
  ⟨3689200,3960058⟩,
  ⟨3689104,3959968⟩,
  ⟨3689008,3959879⟩,
  ⟨3688913,3959789⟩,
  ⟨3688817,3959699⟩,
  ⟨3688721,3959609⟩,
  ⟨3688626,3959520⟩,
  ⟨3688530,3959430⟩,
  ⟨3688434,3959340⟩,
  ⟨3688339,3959251⟩,
  ⟨3688243,3959161⟩,
  ⟨3688148,3959072⟩,
  ⟨3688052,3958982⟩,
  ⟨3687957,3958892⟩,
  ⟨3687861,3958803⟩,
  ⟨3687766,3958713⟩,
  ⟨3687670,3958624⟩,
  ⟨3687575,3958534⟩,
  ⟨3687479,3958445⟩,
  ⟨3687384,3958355⟩,
  ⟨3687288,3958266⟩,
  ⟨3687193,3958176⟩,
  ⟨3687097,3958087⟩
]

theorem screenA135500Block05312_05344 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05312 screenA135500Boundary05344 screenA135500Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5312 screenA135500Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05344_05376 : List CellEndpoint := [
  ⟨3687002,3957998⟩,
  ⟨3686907,3957908⟩,
  ⟨3686811,3957819⟩,
  ⟨3686716,3957729⟩,
  ⟨3686621,3957640⟩,
  ⟨3686525,3957551⟩,
  ⟨3686430,3957461⟩,
  ⟨3686335,3957372⟩,
  ⟨3686240,3957283⟩,
  ⟨3686144,3957193⟩,
  ⟨3686049,3957104⟩,
  ⟨3685954,3957015⟩,
  ⟨3685859,3956926⟩,
  ⟨3685764,3956836⟩,
  ⟨3685668,3956747⟩,
  ⟨3685573,3956658⟩,
  ⟨3685478,3956569⟩,
  ⟨3685383,3956480⟩,
  ⟨3685288,3956391⟩,
  ⟨3685193,3956301⟩,
  ⟨3685098,3956212⟩,
  ⟨3685003,3956123⟩,
  ⟨3684908,3956034⟩,
  ⟨3684813,3955945⟩,
  ⟨3684718,3955856⟩,
  ⟨3684623,3955767⟩,
  ⟨3684528,3955678⟩,
  ⟨3684433,3955589⟩,
  ⟨3684338,3955500⟩,
  ⟨3684243,3955411⟩,
  ⟨3684148,3955322⟩,
  ⟨3684053,3955233⟩
]

theorem screenA135500Block05344_05376 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05344 screenA135500Boundary05376 screenA135500Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5344 screenA135500Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05376_05408 : List CellEndpoint := [
  ⟨3683958,3955144⟩,
  ⟨3683863,3955055⟩,
  ⟨3683768,3954966⟩,
  ⟨3683674,3954877⟩,
  ⟨3683579,3954788⟩,
  ⟨3683484,3954699⟩,
  ⟨3683389,3954611⟩,
  ⟨3683294,3954522⟩,
  ⟨3683200,3954433⟩,
  ⟨3683105,3954344⟩,
  ⟨3683010,3954255⟩,
  ⟨3682915,3954166⟩,
  ⟨3682821,3954078⟩,
  ⟨3682726,3953989⟩,
  ⟨3682631,3953900⟩,
  ⟨3682537,3953811⟩,
  ⟨3682442,3953723⟩,
  ⟨3682348,3953634⟩,
  ⟨3682253,3953545⟩,
  ⟨3682158,3953457⟩,
  ⟨3682064,3953368⟩,
  ⟨3681969,3953279⟩,
  ⟨3681875,3953191⟩,
  ⟨3681780,3953102⟩,
  ⟨3681686,3953014⟩,
  ⟨3681591,3952925⟩,
  ⟨3681497,3952836⟩,
  ⟨3681402,3952748⟩,
  ⟨3681308,3952659⟩,
  ⟨3681213,3952571⟩,
  ⟨3681119,3952482⟩,
  ⟨3681024,3952394⟩
]

theorem screenA135500Block05376_05408 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05376 screenA135500Boundary05408 screenA135500Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5376 screenA135500Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05408_05440 : List CellEndpoint := [
  ⟨3680930,3952305⟩,
  ⟨3680836,3952217⟩,
  ⟨3680741,3952128⟩,
  ⟨3680647,3952040⟩,
  ⟨3680553,3951952⟩,
  ⟨3680458,3951863⟩,
  ⟨3680364,3951775⟩,
  ⟨3680270,3951686⟩,
  ⟨3680175,3951598⟩,
  ⟨3680081,3951510⟩,
  ⟨3679987,3951421⟩,
  ⟨3679893,3951333⟩,
  ⟨3679798,3951245⟩,
  ⟨3679704,3951156⟩,
  ⟨3679610,3951068⟩,
  ⟨3679516,3950980⟩,
  ⟨3679422,3950892⟩,
  ⟨3679328,3950803⟩,
  ⟨3679233,3950715⟩,
  ⟨3679139,3950627⟩,
  ⟨3679045,3950539⟩,
  ⟨3678951,3950451⟩,
  ⟨3678857,3950363⟩,
  ⟨3678763,3950274⟩,
  ⟨3678669,3950186⟩,
  ⟨3678575,3950098⟩,
  ⟨3678481,3950010⟩,
  ⟨3678387,3949922⟩,
  ⟨3678293,3949834⟩,
  ⟨3678199,3949746⟩,
  ⟨3678105,3949658⟩,
  ⟨3678011,3949570⟩
]

theorem screenA135500Block05408_05440 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05408 screenA135500Boundary05440 screenA135500Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5408 screenA135500Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05440_05472 : List CellEndpoint := [
  ⟨3677917,3949482⟩,
  ⟨3677823,3949394⟩,
  ⟨3677729,3949306⟩,
  ⟨3677636,3949218⟩,
  ⟨3677542,3949130⟩,
  ⟨3677448,3949042⟩,
  ⟨3677354,3948954⟩,
  ⟨3677260,3948866⟩,
  ⟨3677166,3948778⟩,
  ⟨3677073,3948690⟩,
  ⟨3676979,3948602⟩,
  ⟨3676885,3948515⟩,
  ⟨3676791,3948427⟩,
  ⟨3676698,3948339⟩,
  ⟨3676604,3948251⟩,
  ⟨3676510,3948163⟩,
  ⟨3676417,3948075⟩,
  ⟨3676323,3947988⟩,
  ⟨3676229,3947900⟩,
  ⟨3676136,3947812⟩,
  ⟨3676042,3947724⟩,
  ⟨3675948,3947637⟩,
  ⟨3675855,3947549⟩,
  ⟨3675761,3947461⟩,
  ⟨3675668,3947374⟩,
  ⟨3675574,3947286⟩,
  ⟨3675481,3947198⟩,
  ⟨3675387,3947111⟩,
  ⟨3675294,3947023⟩,
  ⟨3675200,3946936⟩,
  ⟨3675107,3946848⟩,
  ⟨3675013,3946760⟩
]

theorem screenA135500Block05440_05472 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05440 screenA135500Boundary05472 screenA135500Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5440 screenA135500Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05472_05504 : List CellEndpoint := [
  ⟨3674920,3946673⟩,
  ⟨3674826,3946585⟩,
  ⟨3674733,3946498⟩,
  ⟨3674640,3946410⟩,
  ⟨3674546,3946323⟩,
  ⟨3674453,3946235⟩,
  ⟨3674360,3946148⟩,
  ⟨3674266,3946060⟩,
  ⟨3674173,3945973⟩,
  ⟨3674080,3945885⟩,
  ⟨3673986,3945798⟩,
  ⟨3673893,3945711⟩,
  ⟨3673800,3945623⟩,
  ⟨3673707,3945536⟩,
  ⟨3673613,3945449⟩,
  ⟨3673520,3945361⟩,
  ⟨3673427,3945274⟩,
  ⟨3673334,3945187⟩,
  ⟨3673241,3945099⟩,
  ⟨3673147,3945012⟩,
  ⟨3673054,3944925⟩,
  ⟨3672961,3944837⟩,
  ⟨3672868,3944750⟩,
  ⟨3672775,3944663⟩,
  ⟨3672682,3944576⟩,
  ⟨3672589,3944489⟩,
  ⟨3672496,3944401⟩,
  ⟨3672403,3944314⟩,
  ⟨3672310,3944227⟩,
  ⟨3672217,3944140⟩,
  ⟨3672124,3944053⟩,
  ⟨3672031,3943966⟩
]

theorem screenA135500Block05472_05504 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05472 screenA135500Boundary05504 screenA135500Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5472 screenA135500Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05504_05536 : List CellEndpoint := [
  ⟨3671938,3943879⟩,
  ⟨3671845,3943791⟩,
  ⟨3671752,3943704⟩,
  ⟨3671659,3943617⟩,
  ⟨3671566,3943530⟩,
  ⟨3671473,3943443⟩,
  ⟨3671380,3943356⟩,
  ⟨3671287,3943269⟩,
  ⟨3671195,3943182⟩,
  ⟨3671102,3943095⟩,
  ⟨3671009,3943008⟩,
  ⟨3670916,3942921⟩,
  ⟨3670823,3942834⟩,
  ⟨3670731,3942748⟩,
  ⟨3670638,3942661⟩,
  ⟨3670545,3942574⟩,
  ⟨3670452,3942487⟩,
  ⟨3670360,3942400⟩,
  ⟨3670267,3942313⟩,
  ⟨3670174,3942226⟩,
  ⟨3670081,3942139⟩,
  ⟨3669989,3942053⟩,
  ⟨3669896,3941966⟩,
  ⟨3669804,3941879⟩,
  ⟨3669711,3941792⟩,
  ⟨3669618,3941706⟩,
  ⟨3669526,3941619⟩,
  ⟨3669433,3941532⟩,
  ⟨3669341,3941445⟩,
  ⟨3669248,3941359⟩,
  ⟨3669156,3941272⟩,
  ⟨3669063,3941185⟩
]

theorem screenA135500Block05504_05536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05504 screenA135500Boundary05536 screenA135500Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5504 screenA135500Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05536_05568 : List CellEndpoint := [
  ⟨3668971,3941099⟩,
  ⟨3668878,3941012⟩,
  ⟨3668786,3940925⟩,
  ⟨3668693,3940839⟩,
  ⟨3668601,3940752⟩,
  ⟨3668508,3940666⟩,
  ⟨3668416,3940579⟩,
  ⟨3668323,3940493⟩,
  ⟨3668231,3940406⟩,
  ⟨3668139,3940319⟩,
  ⟨3668046,3940233⟩,
  ⟨3667954,3940146⟩,
  ⟨3667862,3940060⟩,
  ⟨3667769,3939973⟩,
  ⟨3667677,3939887⟩,
  ⟨3667585,3939801⟩,
  ⟨3667493,3939714⟩,
  ⟨3667400,3939628⟩,
  ⟨3667308,3939541⟩,
  ⟨3667216,3939455⟩,
  ⟨3667124,3939369⟩,
  ⟨3667031,3939282⟩,
  ⟨3666939,3939196⟩,
  ⟨3666847,3939110⟩,
  ⟨3666755,3939023⟩,
  ⟨3666663,3938937⟩,
  ⟨3666571,3938851⟩,
  ⟨3666479,3938764⟩,
  ⟨3666386,3938678⟩,
  ⟨3666294,3938592⟩,
  ⟨3666202,3938506⟩,
  ⟨3666110,3938419⟩
]

theorem screenA135500Block05536_05568 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05536 screenA135500Boundary05568 screenA135500Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5536 screenA135500Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05568_05600 : List CellEndpoint := [
  ⟨3666018,3938333⟩,
  ⟨3665926,3938247⟩,
  ⟨3665834,3938161⟩,
  ⟨3665742,3938075⟩,
  ⟨3665650,3937988⟩,
  ⟨3665558,3937902⟩,
  ⟨3665466,3937816⟩,
  ⟨3665374,3937730⟩,
  ⟨3665282,3937644⟩,
  ⟨3665190,3937558⟩,
  ⟨3665099,3937472⟩,
  ⟨3665007,3937386⟩,
  ⟨3664915,3937300⟩,
  ⟨3664823,3937214⟩,
  ⟨3664731,3937128⟩,
  ⟨3664639,3937042⟩,
  ⟨3664548,3936956⟩,
  ⟨3664456,3936870⟩,
  ⟨3664364,3936784⟩,
  ⟨3664272,3936698⟩,
  ⟨3664180,3936612⟩,
  ⟨3664089,3936526⟩,
  ⟨3663997,3936440⟩,
  ⟨3663905,3936354⟩,
  ⟨3663814,3936268⟩,
  ⟨3663722,3936182⟩,
  ⟨3663630,3936096⟩,
  ⟨3663539,3936011⟩,
  ⟨3663447,3935925⟩,
  ⟨3663355,3935839⟩,
  ⟨3663264,3935753⟩,
  ⟨3663172,3935667⟩
]

theorem screenA135500Block05568_05600 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05568 screenA135500Boundary05600 screenA135500Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5568 screenA135500Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05600_05632 : List CellEndpoint := [
  ⟨3663081,3935582⟩,
  ⟨3662989,3935496⟩,
  ⟨3662897,3935410⟩,
  ⟨3662806,3935324⟩,
  ⟨3662714,3935239⟩,
  ⟨3662623,3935153⟩,
  ⟨3662531,3935067⟩,
  ⟨3662440,3934982⟩,
  ⟨3662348,3934896⟩,
  ⟨3662257,3934810⟩,
  ⟨3662165,3934725⟩,
  ⟨3662074,3934639⟩,
  ⟨3661983,3934553⟩,
  ⟨3661891,3934468⟩,
  ⟨3661800,3934382⟩,
  ⟨3661708,3934297⟩,
  ⟨3661617,3934211⟩,
  ⟨3661526,3934126⟩,
  ⟨3661434,3934040⟩,
  ⟨3661343,3933955⟩,
  ⟨3661252,3933869⟩,
  ⟨3661161,3933784⟩,
  ⟨3661069,3933698⟩,
  ⟨3660978,3933613⟩,
  ⟨3660887,3933527⟩,
  ⟨3660796,3933442⟩,
  ⟨3660704,3933356⟩,
  ⟨3660613,3933271⟩,
  ⟨3660522,3933186⟩,
  ⟨3660431,3933100⟩,
  ⟨3660340,3933015⟩,
  ⟨3660248,3932929⟩
]

theorem screenA135500Block05600_05632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05600 screenA135500Boundary05632 screenA135500Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5600 screenA135500Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05120_05184 : List CellEndpoint := screenA135500Rows05120_05152++screenA135500Rows05152_05184
theorem screenA135500Block05120_05184 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05120 screenA135500Boundary05184 screenA135500Rows05120_05184 :=
  screenA135500Block05120_05152.append screenA135500Block05152_05184

def screenA135500Rows05184_05248 : List CellEndpoint := screenA135500Rows05184_05216++screenA135500Rows05216_05248
theorem screenA135500Block05184_05248 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05184 screenA135500Boundary05248 screenA135500Rows05184_05248 :=
  screenA135500Block05184_05216.append screenA135500Block05216_05248

def screenA135500Rows05120_05248 : List CellEndpoint := screenA135500Rows05120_05184++screenA135500Rows05184_05248
theorem screenA135500Block05120_05248 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05120 screenA135500Boundary05248 screenA135500Rows05120_05248 :=
  screenA135500Block05120_05184.append screenA135500Block05184_05248

def screenA135500Rows05248_05312 : List CellEndpoint := screenA135500Rows05248_05280++screenA135500Rows05280_05312
theorem screenA135500Block05248_05312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05248 screenA135500Boundary05312 screenA135500Rows05248_05312 :=
  screenA135500Block05248_05280.append screenA135500Block05280_05312

def screenA135500Rows05312_05376 : List CellEndpoint := screenA135500Rows05312_05344++screenA135500Rows05344_05376
theorem screenA135500Block05312_05376 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05312 screenA135500Boundary05376 screenA135500Rows05312_05376 :=
  screenA135500Block05312_05344.append screenA135500Block05344_05376

def screenA135500Rows05248_05376 : List CellEndpoint := screenA135500Rows05248_05312++screenA135500Rows05312_05376
theorem screenA135500Block05248_05376 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05248 screenA135500Boundary05376 screenA135500Rows05248_05376 :=
  screenA135500Block05248_05312.append screenA135500Block05312_05376

def screenA135500Rows05120_05376 : List CellEndpoint := screenA135500Rows05120_05248++screenA135500Rows05248_05376
theorem screenA135500Block05120_05376 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05120 screenA135500Boundary05376 screenA135500Rows05120_05376 :=
  screenA135500Block05120_05248.append screenA135500Block05248_05376

def screenA135500Rows05376_05440 : List CellEndpoint := screenA135500Rows05376_05408++screenA135500Rows05408_05440
theorem screenA135500Block05376_05440 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05376 screenA135500Boundary05440 screenA135500Rows05376_05440 :=
  screenA135500Block05376_05408.append screenA135500Block05408_05440

def screenA135500Rows05440_05504 : List CellEndpoint := screenA135500Rows05440_05472++screenA135500Rows05472_05504
theorem screenA135500Block05440_05504 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05440 screenA135500Boundary05504 screenA135500Rows05440_05504 :=
  screenA135500Block05440_05472.append screenA135500Block05472_05504

def screenA135500Rows05376_05504 : List CellEndpoint := screenA135500Rows05376_05440++screenA135500Rows05440_05504
theorem screenA135500Block05376_05504 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05376 screenA135500Boundary05504 screenA135500Rows05376_05504 :=
  screenA135500Block05376_05440.append screenA135500Block05440_05504

def screenA135500Rows05504_05568 : List CellEndpoint := screenA135500Rows05504_05536++screenA135500Rows05536_05568
theorem screenA135500Block05504_05568 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05504 screenA135500Boundary05568 screenA135500Rows05504_05568 :=
  screenA135500Block05504_05536.append screenA135500Block05536_05568

def screenA135500Rows05568_05632 : List CellEndpoint := screenA135500Rows05568_05600++screenA135500Rows05600_05632
theorem screenA135500Block05568_05632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05568 screenA135500Boundary05632 screenA135500Rows05568_05632 :=
  screenA135500Block05568_05600.append screenA135500Block05600_05632

def screenA135500Rows05504_05632 : List CellEndpoint := screenA135500Rows05504_05568++screenA135500Rows05568_05632
theorem screenA135500Block05504_05632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05504 screenA135500Boundary05632 screenA135500Rows05504_05632 :=
  screenA135500Block05504_05568.append screenA135500Block05568_05632

def screenA135500Rows05376_05632 : List CellEndpoint := screenA135500Rows05376_05504++screenA135500Rows05504_05632
theorem screenA135500Block05376_05632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05376 screenA135500Boundary05632 screenA135500Rows05376_05632 :=
  screenA135500Block05376_05504.append screenA135500Block05504_05632

def screenA135500Rows05120_05632 : List CellEndpoint := screenA135500Rows05120_05376++screenA135500Rows05376_05632
theorem screenA135500Block05120_05632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05120 screenA135500Boundary05632 screenA135500Rows05120_05632 :=
  screenA135500Block05120_05376.append screenA135500Block05376_05632

end V8.RealModel.ScreenGrid
