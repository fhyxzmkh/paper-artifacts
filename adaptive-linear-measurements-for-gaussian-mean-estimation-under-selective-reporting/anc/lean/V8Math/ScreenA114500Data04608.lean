import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows04608_04640 : List CellEndpoint := [
  ⟨3715978,3985159⟩,
  ⟨3715868,3985056⟩,
  ⟨3715758,3984953⟩,
  ⟨3715649,3984850⟩,
  ⟨3715539,3984747⟩,
  ⟨3715429,3984644⟩,
  ⟨3715320,3984541⟩,
  ⟨3715210,3984438⟩,
  ⟨3715100,3984336⟩,
  ⟨3714991,3984233⟩,
  ⟨3714881,3984130⟩,
  ⟨3714772,3984027⟩,
  ⟨3714662,3983924⟩,
  ⟨3714553,3983821⟩,
  ⟨3714443,3983719⟩,
  ⟨3714334,3983616⟩,
  ⟨3714224,3983513⟩,
  ⟨3714115,3983410⟩,
  ⟨3714006,3983308⟩,
  ⟨3713896,3983205⟩,
  ⟨3713787,3983102⟩,
  ⟨3713678,3983000⟩,
  ⟨3713568,3982897⟩,
  ⟨3713459,3982794⟩,
  ⟨3713350,3982692⟩,
  ⟨3713240,3982589⟩,
  ⟨3713131,3982487⟩,
  ⟨3713022,3982384⟩,
  ⟨3712913,3982282⟩,
  ⟨3712804,3982179⟩,
  ⟨3712695,3982077⟩,
  ⟨3712585,3981974⟩
]

theorem screenA114500Block04608_04640 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04608 screenA114500Boundary04640 screenA114500Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4608 screenA114500Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04640_04672 : List CellEndpoint := [
  ⟨3712476,3981872⟩,
  ⟨3712367,3981769⟩,
  ⟨3712258,3981667⟩,
  ⟨3712149,3981565⟩,
  ⟨3712040,3981462⟩,
  ⟨3711931,3981360⟩,
  ⟨3711822,3981258⟩,
  ⟨3711713,3981155⟩,
  ⟨3711604,3981053⟩,
  ⟨3711495,3980951⟩,
  ⟨3711387,3980848⟩,
  ⟨3711278,3980746⟩,
  ⟨3711169,3980644⟩,
  ⟨3711060,3980542⟩,
  ⟨3710951,3980440⟩,
  ⟨3710842,3980338⟩,
  ⟨3710734,3980235⟩,
  ⟨3710625,3980133⟩,
  ⟨3710516,3980031⟩,
  ⟨3710407,3979929⟩,
  ⟨3710299,3979827⟩,
  ⟨3710190,3979725⟩,
  ⟨3710081,3979623⟩,
  ⟨3709973,3979521⟩,
  ⟨3709864,3979419⟩,
  ⟨3709756,3979317⟩,
  ⟨3709647,3979215⟩,
  ⟨3709538,3979113⟩,
  ⟨3709430,3979012⟩,
  ⟨3709321,3978910⟩,
  ⟨3709213,3978808⟩,
  ⟨3709105,3978706⟩
]

theorem screenA114500Block04640_04672 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04640 screenA114500Boundary04672 screenA114500Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4640 screenA114500Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04672_04704 : List CellEndpoint := [
  ⟨3708996,3978604⟩,
  ⟨3708888,3978502⟩,
  ⟨3708779,3978401⟩,
  ⟨3708671,3978299⟩,
  ⟨3708563,3978197⟩,
  ⟨3708454,3978095⟩,
  ⟨3708346,3977994⟩,
  ⟨3708238,3977892⟩,
  ⟨3708129,3977790⟩,
  ⟨3708021,3977689⟩,
  ⟨3707913,3977587⟩,
  ⟨3707805,3977486⟩,
  ⟨3707696,3977384⟩,
  ⟨3707588,3977282⟩,
  ⟨3707480,3977181⟩,
  ⟨3707372,3977079⟩,
  ⟨3707264,3976978⟩,
  ⟨3707156,3976876⟩,
  ⟨3707048,3976775⟩,
  ⟨3706940,3976674⟩,
  ⟨3706831,3976572⟩,
  ⟨3706723,3976471⟩,
  ⟨3706615,3976369⟩,
  ⟨3706507,3976268⟩,
  ⟨3706400,3976167⟩,
  ⟨3706292,3976065⟩,
  ⟨3706184,3975964⟩,
  ⟨3706076,3975863⟩,
  ⟨3705968,3975761⟩,
  ⟨3705860,3975660⟩,
  ⟨3705752,3975559⟩,
  ⟨3705644,3975458⟩
]

theorem screenA114500Block04672_04704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04672 screenA114500Boundary04704 screenA114500Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4672 screenA114500Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04704_04736 : List CellEndpoint := [
  ⟨3705537,3975357⟩,
  ⟨3705429,3975255⟩,
  ⟨3705321,3975154⟩,
  ⟨3705213,3975053⟩,
  ⟨3705106,3974952⟩,
  ⟨3704998,3974851⟩,
  ⟨3704890,3974750⟩,
  ⟨3704783,3974649⟩,
  ⟨3704675,3974548⟩,
  ⟨3704567,3974447⟩,
  ⟨3704460,3974346⟩,
  ⟨3704352,3974245⟩,
  ⟨3704245,3974144⟩,
  ⟨3704137,3974043⟩,
  ⟨3704030,3973942⟩,
  ⟨3703922,3973841⟩,
  ⟨3703815,3973740⟩,
  ⟨3703707,3973639⟩,
  ⟨3703600,3973538⟩,
  ⟨3703492,3973438⟩,
  ⟨3703385,3973337⟩,
  ⟨3703278,3973236⟩,
  ⟨3703170,3973135⟩,
  ⟨3703063,3973034⟩,
  ⟨3702956,3972934⟩,
  ⟨3702848,3972833⟩,
  ⟨3702741,3972732⟩,
  ⟨3702634,3972632⟩,
  ⟨3702526,3972531⟩,
  ⟨3702419,3972430⟩,
  ⟨3702312,3972330⟩,
  ⟨3702205,3972229⟩
]

theorem screenA114500Block04704_04736 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04704 screenA114500Boundary04736 screenA114500Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4704 screenA114500Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04736_04768 : List CellEndpoint := [
  ⟨3702098,3972129⟩,
  ⟨3701991,3972028⟩,
  ⟨3701883,3971927⟩,
  ⟨3701776,3971827⟩,
  ⟨3701669,3971726⟩,
  ⟨3701562,3971626⟩,
  ⟨3701455,3971526⟩,
  ⟨3701348,3971425⟩,
  ⟨3701241,3971325⟩,
  ⟨3701134,3971224⟩,
  ⟨3701027,3971124⟩,
  ⟨3700920,3971023⟩,
  ⟨3700813,3970923⟩,
  ⟨3700706,3970823⟩,
  ⟨3700600,3970722⟩,
  ⟨3700493,3970622⟩,
  ⟨3700386,3970522⟩,
  ⟨3700279,3970422⟩,
  ⟨3700172,3970321⟩,
  ⟨3700065,3970221⟩,
  ⟨3699959,3970121⟩,
  ⟨3699852,3970021⟩,
  ⟨3699745,3969921⟩,
  ⟨3699638,3969820⟩,
  ⟨3699532,3969720⟩,
  ⟨3699425,3969620⟩,
  ⟨3699318,3969520⟩,
  ⟨3699212,3969420⟩,
  ⟨3699105,3969320⟩,
  ⟨3698999,3969220⟩,
  ⟨3698892,3969120⟩,
  ⟨3698786,3969020⟩
]

theorem screenA114500Block04736_04768 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04736 screenA114500Boundary04768 screenA114500Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4736 screenA114500Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04768_04800 : List CellEndpoint := [
  ⟨3698679,3968920⟩,
  ⟨3698572,3968820⟩,
  ⟨3698466,3968720⟩,
  ⟨3698360,3968620⟩,
  ⟨3698253,3968520⟩,
  ⟨3698147,3968420⟩,
  ⟨3698040,3968321⟩,
  ⟨3697934,3968221⟩,
  ⟨3697827,3968121⟩,
  ⟨3697721,3968021⟩,
  ⟨3697615,3967921⟩,
  ⟨3697508,3967821⟩,
  ⟨3697402,3967722⟩,
  ⟨3697296,3967622⟩,
  ⟨3697190,3967522⟩,
  ⟨3697083,3967423⟩,
  ⟨3696977,3967323⟩,
  ⟨3696871,3967223⟩,
  ⟨3696765,3967124⟩,
  ⟨3696659,3967024⟩,
  ⟨3696552,3966924⟩,
  ⟨3696446,3966825⟩,
  ⟨3696340,3966725⟩,
  ⟨3696234,3966626⟩,
  ⟨3696128,3966526⟩,
  ⟨3696022,3966427⟩,
  ⟨3695916,3966327⟩,
  ⟨3695810,3966228⟩,
  ⟨3695704,3966128⟩,
  ⟨3695598,3966029⟩,
  ⟨3695492,3965929⟩,
  ⟨3695386,3965830⟩
]

theorem screenA114500Block04768_04800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04768 screenA114500Boundary04800 screenA114500Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4768 screenA114500Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04800_04832 : List CellEndpoint := [
  ⟨3695280,3965731⟩,
  ⟨3695174,3965631⟩,
  ⟨3695069,3965532⟩,
  ⟨3694963,3965433⟩,
  ⟨3694857,3965333⟩,
  ⟨3694751,3965234⟩,
  ⟨3694645,3965135⟩,
  ⟨3694539,3965035⟩,
  ⟨3694434,3964936⟩,
  ⟨3694328,3964837⟩,
  ⟨3694222,3964738⟩,
  ⟨3694117,3964639⟩,
  ⟨3694011,3964539⟩,
  ⟨3693905,3964440⟩,
  ⟨3693800,3964341⟩,
  ⟨3693694,3964242⟩,
  ⟨3693588,3964143⟩,
  ⟨3693483,3964044⟩,
  ⟨3693377,3963945⟩,
  ⟨3693272,3963846⟩,
  ⟨3693166,3963747⟩,
  ⟨3693061,3963648⟩,
  ⟨3692955,3963549⟩,
  ⟨3692850,3963450⟩,
  ⟨3692744,3963351⟩,
  ⟨3692639,3963252⟩,
  ⟨3692533,3963153⟩,
  ⟨3692428,3963054⟩,
  ⟨3692323,3962955⟩,
  ⟨3692217,3962856⟩,
  ⟨3692112,3962758⟩,
  ⟨3692007,3962659⟩
]

theorem screenA114500Block04800_04832 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04800 screenA114500Boundary04832 screenA114500Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4800 screenA114500Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04832_04864 : List CellEndpoint := [
  ⟨3691901,3962560⟩,
  ⟨3691796,3962461⟩,
  ⟨3691691,3962362⟩,
  ⟨3691586,3962264⟩,
  ⟨3691480,3962165⟩,
  ⟨3691375,3962066⟩,
  ⟨3691270,3961968⟩,
  ⟨3691165,3961869⟩,
  ⟨3691060,3961770⟩,
  ⟨3690955,3961672⟩,
  ⟨3690849,3961573⟩,
  ⟨3690744,3961474⟩,
  ⟨3690639,3961376⟩,
  ⟨3690534,3961277⟩,
  ⟨3690429,3961179⟩,
  ⟨3690324,3961080⟩,
  ⟨3690219,3960982⟩,
  ⟨3690114,3960883⟩,
  ⟨3690009,3960785⟩,
  ⟨3689904,3960686⟩,
  ⟨3689799,3960588⟩,
  ⟨3689695,3960490⟩,
  ⟨3689590,3960391⟩,
  ⟨3689485,3960293⟩,
  ⟨3689380,3960194⟩,
  ⟨3689275,3960096⟩,
  ⟨3689170,3959998⟩,
  ⟨3689065,3959899⟩,
  ⟨3688961,3959801⟩,
  ⟨3688856,3959703⟩,
  ⟨3688751,3959605⟩,
  ⟨3688647,3959506⟩
]

theorem screenA114500Block04832_04864 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04832 screenA114500Boundary04864 screenA114500Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4832 screenA114500Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04864_04896 : List CellEndpoint := [
  ⟨3688542,3959408⟩,
  ⟨3688437,3959310⟩,
  ⟨3688333,3959212⟩,
  ⟨3688228,3959114⟩,
  ⟨3688123,3959015⟩,
  ⟨3688019,3958917⟩,
  ⟨3687914,3958819⟩,
  ⟨3687810,3958721⟩,
  ⟨3687705,3958623⟩,
  ⟨3687600,3958525⟩,
  ⟨3687496,3958427⟩,
  ⟨3687391,3958329⟩,
  ⟨3687287,3958231⟩,
  ⟨3687183,3958133⟩,
  ⟨3687078,3958035⟩,
  ⟨3686974,3957937⟩,
  ⟨3686869,3957839⟩,
  ⟨3686765,3957741⟩,
  ⟨3686661,3957643⟩,
  ⟨3686556,3957545⟩,
  ⟨3686452,3957448⟩,
  ⟨3686348,3957350⟩,
  ⟨3686243,3957252⟩,
  ⟨3686139,3957154⟩,
  ⟨3686035,3957056⟩,
  ⟨3685931,3956959⟩,
  ⟨3685826,3956861⟩,
  ⟨3685722,3956763⟩,
  ⟨3685618,3956665⟩,
  ⟨3685514,3956568⟩,
  ⟨3685410,3956470⟩,
  ⟨3685306,3956372⟩
]

theorem screenA114500Block04864_04896 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04864 screenA114500Boundary04896 screenA114500Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4864 screenA114500Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04896_04928 : List CellEndpoint := [
  ⟨3685202,3956275⟩,
  ⟨3685098,3956177⟩,
  ⟨3684993,3956079⟩,
  ⟨3684889,3955982⟩,
  ⟨3684785,3955884⟩,
  ⟨3684681,3955787⟩,
  ⟨3684577,3955689⟩,
  ⟨3684473,3955592⟩,
  ⟨3684370,3955494⟩,
  ⟨3684266,3955397⟩,
  ⟨3684162,3955299⟩,
  ⟨3684058,3955202⟩,
  ⟨3683954,3955104⟩,
  ⟨3683850,3955007⟩,
  ⟨3683746,3954910⟩,
  ⟨3683642,3954812⟩,
  ⟨3683539,3954715⟩,
  ⟨3683435,3954617⟩,
  ⟨3683331,3954520⟩,
  ⟨3683227,3954423⟩,
  ⟨3683124,3954326⟩,
  ⟨3683020,3954228⟩,
  ⟨3682916,3954131⟩,
  ⟨3682813,3954034⟩,
  ⟨3682709,3953937⟩,
  ⟨3682605,3953839⟩,
  ⟨3682502,3953742⟩,
  ⟨3682398,3953645⟩,
  ⟨3682295,3953548⟩,
  ⟨3682191,3953451⟩,
  ⟨3682087,3953354⟩,
  ⟨3681984,3953257⟩
]

theorem screenA114500Block04896_04928 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04896 screenA114500Boundary04928 screenA114500Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4896 screenA114500Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04928_04960 : List CellEndpoint := [
  ⟨3681880,3953159⟩,
  ⟨3681777,3953062⟩,
  ⟨3681673,3952965⟩,
  ⟨3681570,3952868⟩,
  ⟨3681467,3952771⟩,
  ⟨3681363,3952674⟩,
  ⟨3681260,3952577⟩,
  ⟨3681156,3952480⟩,
  ⟨3681053,3952383⟩,
  ⟨3680950,3952287⟩,
  ⟨3680846,3952190⟩,
  ⟨3680743,3952093⟩,
  ⟨3680640,3951996⟩,
  ⟨3680537,3951899⟩,
  ⟨3680433,3951802⟩,
  ⟨3680330,3951705⟩,
  ⟨3680227,3951609⟩,
  ⟨3680124,3951512⟩,
  ⟨3680020,3951415⟩,
  ⟨3679917,3951318⟩,
  ⟨3679814,3951222⟩,
  ⟨3679711,3951125⟩,
  ⟨3679608,3951028⟩,
  ⟨3679505,3950932⟩,
  ⟨3679402,3950835⟩,
  ⟨3679299,3950738⟩,
  ⟨3679196,3950642⟩,
  ⟨3679093,3950545⟩,
  ⟨3678990,3950448⟩,
  ⟨3678887,3950352⟩,
  ⟨3678784,3950255⟩,
  ⟨3678681,3950159⟩
]

theorem screenA114500Block04928_04960 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04928 screenA114500Boundary04960 screenA114500Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4928 screenA114500Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04960_04992 : List CellEndpoint := [
  ⟨3678578,3950062⟩,
  ⟨3678475,3949966⟩,
  ⟨3678372,3949869⟩,
  ⟨3678269,3949773⟩,
  ⟨3678166,3949676⟩,
  ⟨3678064,3949580⟩,
  ⟨3677961,3949483⟩,
  ⟨3677858,3949387⟩,
  ⟨3677755,3949291⟩,
  ⟨3677652,3949194⟩,
  ⟨3677550,3949098⟩,
  ⟨3677447,3949002⟩,
  ⟨3677344,3948905⟩,
  ⟨3677242,3948809⟩,
  ⟨3677139,3948713⟩,
  ⟨3677036,3948616⟩,
  ⟨3676934,3948520⟩,
  ⟨3676831,3948424⟩,
  ⟨3676728,3948328⟩,
  ⟨3676626,3948232⟩,
  ⟨3676523,3948135⟩,
  ⟨3676421,3948039⟩,
  ⟨3676318,3947943⟩,
  ⟨3676216,3947847⟩,
  ⟨3676113,3947751⟩,
  ⟨3676011,3947655⟩,
  ⟨3675908,3947559⟩,
  ⟨3675806,3947463⟩,
  ⟨3675703,3947367⟩,
  ⟨3675601,3947271⟩,
  ⟨3675499,3947175⟩,
  ⟨3675396,3947079⟩
]

theorem screenA114500Block04960_04992 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04960 screenA114500Boundary04992 screenA114500Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4960 screenA114500Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04992_05024 : List CellEndpoint := [
  ⟨3675294,3946983⟩,
  ⟨3675192,3946887⟩,
  ⟨3675089,3946791⟩,
  ⟨3674987,3946695⟩,
  ⟨3674885,3946599⟩,
  ⟨3674782,3946503⟩,
  ⟨3674680,3946407⟩,
  ⟨3674578,3946311⟩,
  ⟨3674476,3946216⟩,
  ⟨3674374,3946120⟩,
  ⟨3674271,3946024⟩,
  ⟨3674169,3945928⟩,
  ⟨3674067,3945832⟩,
  ⟨3673965,3945737⟩,
  ⟨3673863,3945641⟩,
  ⟨3673761,3945545⟩,
  ⟨3673659,3945450⟩,
  ⟨3673557,3945354⟩,
  ⟨3673455,3945258⟩,
  ⟨3673353,3945163⟩,
  ⟨3673251,3945067⟩,
  ⟨3673149,3944971⟩,
  ⟨3673047,3944876⟩,
  ⟨3672945,3944780⟩,
  ⟨3672843,3944685⟩,
  ⟨3672741,3944589⟩,
  ⟨3672639,3944493⟩,
  ⟨3672537,3944398⟩,
  ⟨3672435,3944302⟩,
  ⟨3672334,3944207⟩,
  ⟨3672232,3944112⟩,
  ⟨3672130,3944016⟩
]

theorem screenA114500Block04992_05024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04992 screenA114500Boundary05024 screenA114500Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4992 screenA114500Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05024_05056 : List CellEndpoint := [
  ⟨3672028,3943921⟩,
  ⟨3671927,3943825⟩,
  ⟨3671825,3943730⟩,
  ⟨3671723,3943635⟩,
  ⟨3671621,3943539⟩,
  ⟨3671520,3943444⟩,
  ⟨3671418,3943349⟩,
  ⟨3671316,3943253⟩,
  ⟨3671215,3943158⟩,
  ⟨3671113,3943063⟩,
  ⟨3671011,3942967⟩,
  ⟨3670910,3942872⟩,
  ⟨3670808,3942777⟩,
  ⟨3670707,3942682⟩,
  ⟨3670605,3942587⟩,
  ⟨3670504,3942491⟩,
  ⟨3670402,3942396⟩,
  ⟨3670301,3942301⟩,
  ⟨3670199,3942206⟩,
  ⟨3670098,3942111⟩,
  ⟨3669996,3942016⟩,
  ⟨3669895,3941921⟩,
  ⟨3669794,3941826⟩,
  ⟨3669692,3941731⟩,
  ⟨3669591,3941636⟩,
  ⟨3669490,3941541⟩,
  ⟨3669388,3941446⟩,
  ⟨3669287,3941351⟩,
  ⟨3669186,3941256⟩,
  ⟨3669084,3941161⟩,
  ⟨3668983,3941066⟩,
  ⟨3668882,3940971⟩
]

theorem screenA114500Block05024_05056 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05024 screenA114500Boundary05056 screenA114500Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5024 screenA114500Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05056_05088 : List CellEndpoint := [
  ⟨3668781,3940876⟩,
  ⟨3668679,3940781⟩,
  ⟨3668578,3940686⟩,
  ⟨3668477,3940591⟩,
  ⟨3668376,3940497⟩,
  ⟨3668275,3940402⟩,
  ⟨3668174,3940307⟩,
  ⟨3668073,3940212⟩,
  ⟨3667972,3940118⟩,
  ⟨3667870,3940023⟩,
  ⟨3667769,3939928⟩,
  ⟨3667668,3939833⟩,
  ⟨3667567,3939739⟩,
  ⟨3667466,3939644⟩,
  ⟨3667365,3939549⟩,
  ⟨3667264,3939455⟩,
  ⟨3667164,3939360⟩,
  ⟨3667063,3939266⟩,
  ⟨3666962,3939171⟩,
  ⟨3666861,3939076⟩,
  ⟨3666760,3938982⟩,
  ⟨3666659,3938887⟩,
  ⟨3666558,3938793⟩,
  ⟨3666457,3938698⟩,
  ⟨3666357,3938604⟩,
  ⟨3666256,3938509⟩,
  ⟨3666155,3938415⟩,
  ⟨3666054,3938320⟩,
  ⟨3665954,3938226⟩,
  ⟨3665853,3938132⟩,
  ⟨3665752,3938037⟩,
  ⟨3665652,3937943⟩
]

theorem screenA114500Block05056_05088 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05056 screenA114500Boundary05088 screenA114500Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5056 screenA114500Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05088_05120 : List CellEndpoint := [
  ⟨3665551,3937848⟩,
  ⟨3665450,3937754⟩,
  ⟨3665350,3937660⟩,
  ⟨3665249,3937566⟩,
  ⟨3665148,3937471⟩,
  ⟨3665048,3937377⟩,
  ⟨3664947,3937283⟩,
  ⟨3664847,3937188⟩,
  ⟨3664746,3937094⟩,
  ⟨3664646,3937000⟩,
  ⟨3664545,3936906⟩,
  ⟨3664445,3936812⟩,
  ⟨3664344,3936718⟩,
  ⟨3664244,3936623⟩,
  ⟨3664143,3936529⟩,
  ⟨3664043,3936435⟩,
  ⟨3663943,3936341⟩,
  ⟨3663842,3936247⟩,
  ⟨3663742,3936153⟩,
  ⟨3663642,3936059⟩,
  ⟨3663541,3935965⟩,
  ⟨3663441,3935871⟩,
  ⟨3663341,3935777⟩,
  ⟨3663240,3935683⟩,
  ⟨3663140,3935589⟩,
  ⟨3663040,3935495⟩,
  ⟨3662940,3935401⟩,
  ⟨3662840,3935307⟩,
  ⟨3662739,3935213⟩,
  ⟨3662639,3935119⟩,
  ⟨3662539,3935026⟩,
  ⟨3662439,3934932⟩
]

theorem screenA114500Block05088_05120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05088 screenA114500Boundary05120 screenA114500Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5088 screenA114500Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04608_04672 : List CellEndpoint := screenA114500Rows04608_04640++screenA114500Rows04640_04672
theorem screenA114500Block04608_04672 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04608 screenA114500Boundary04672 screenA114500Rows04608_04672 :=
  screenA114500Block04608_04640.append screenA114500Block04640_04672

def screenA114500Rows04672_04736 : List CellEndpoint := screenA114500Rows04672_04704++screenA114500Rows04704_04736
theorem screenA114500Block04672_04736 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04672 screenA114500Boundary04736 screenA114500Rows04672_04736 :=
  screenA114500Block04672_04704.append screenA114500Block04704_04736

def screenA114500Rows04608_04736 : List CellEndpoint := screenA114500Rows04608_04672++screenA114500Rows04672_04736
theorem screenA114500Block04608_04736 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04608 screenA114500Boundary04736 screenA114500Rows04608_04736 :=
  screenA114500Block04608_04672.append screenA114500Block04672_04736

def screenA114500Rows04736_04800 : List CellEndpoint := screenA114500Rows04736_04768++screenA114500Rows04768_04800
theorem screenA114500Block04736_04800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04736 screenA114500Boundary04800 screenA114500Rows04736_04800 :=
  screenA114500Block04736_04768.append screenA114500Block04768_04800

def screenA114500Rows04800_04864 : List CellEndpoint := screenA114500Rows04800_04832++screenA114500Rows04832_04864
theorem screenA114500Block04800_04864 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04800 screenA114500Boundary04864 screenA114500Rows04800_04864 :=
  screenA114500Block04800_04832.append screenA114500Block04832_04864

def screenA114500Rows04736_04864 : List CellEndpoint := screenA114500Rows04736_04800++screenA114500Rows04800_04864
theorem screenA114500Block04736_04864 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04736 screenA114500Boundary04864 screenA114500Rows04736_04864 :=
  screenA114500Block04736_04800.append screenA114500Block04800_04864

def screenA114500Rows04608_04864 : List CellEndpoint := screenA114500Rows04608_04736++screenA114500Rows04736_04864
theorem screenA114500Block04608_04864 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04608 screenA114500Boundary04864 screenA114500Rows04608_04864 :=
  screenA114500Block04608_04736.append screenA114500Block04736_04864

def screenA114500Rows04864_04928 : List CellEndpoint := screenA114500Rows04864_04896++screenA114500Rows04896_04928
theorem screenA114500Block04864_04928 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04864 screenA114500Boundary04928 screenA114500Rows04864_04928 :=
  screenA114500Block04864_04896.append screenA114500Block04896_04928

def screenA114500Rows04928_04992 : List CellEndpoint := screenA114500Rows04928_04960++screenA114500Rows04960_04992
theorem screenA114500Block04928_04992 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04928 screenA114500Boundary04992 screenA114500Rows04928_04992 :=
  screenA114500Block04928_04960.append screenA114500Block04960_04992

def screenA114500Rows04864_04992 : List CellEndpoint := screenA114500Rows04864_04928++screenA114500Rows04928_04992
theorem screenA114500Block04864_04992 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04864 screenA114500Boundary04992 screenA114500Rows04864_04992 :=
  screenA114500Block04864_04928.append screenA114500Block04928_04992

def screenA114500Rows04992_05056 : List CellEndpoint := screenA114500Rows04992_05024++screenA114500Rows05024_05056
theorem screenA114500Block04992_05056 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04992 screenA114500Boundary05056 screenA114500Rows04992_05056 :=
  screenA114500Block04992_05024.append screenA114500Block05024_05056

def screenA114500Rows05056_05120 : List CellEndpoint := screenA114500Rows05056_05088++screenA114500Rows05088_05120
theorem screenA114500Block05056_05120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05056 screenA114500Boundary05120 screenA114500Rows05056_05120 :=
  screenA114500Block05056_05088.append screenA114500Block05088_05120

def screenA114500Rows04992_05120 : List CellEndpoint := screenA114500Rows04992_05056++screenA114500Rows05056_05120
theorem screenA114500Block04992_05120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04992 screenA114500Boundary05120 screenA114500Rows04992_05120 :=
  screenA114500Block04992_05056.append screenA114500Block05056_05120

def screenA114500Rows04864_05120 : List CellEndpoint := screenA114500Rows04864_04992++screenA114500Rows04992_05120
theorem screenA114500Block04864_05120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04864 screenA114500Boundary05120 screenA114500Rows04864_05120 :=
  screenA114500Block04864_04992.append screenA114500Block04992_05120

def screenA114500Rows04608_05120 : List CellEndpoint := screenA114500Rows04608_04864++screenA114500Rows04864_05120
theorem screenA114500Block04608_05120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04608 screenA114500Boundary05120 screenA114500Rows04608_05120 :=
  screenA114500Block04608_04864.append screenA114500Block04864_05120

end V8.RealModel.ScreenGrid
