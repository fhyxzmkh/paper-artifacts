import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows07680_07712 : List CellEndpoint := [
  ⟨3870253,4130569⟩,
  ⟨3870189,4130509⟩,
  ⟨3870125,4130449⟩,
  ⟨3870062,4130390⟩,
  ⟨3869998,4130330⟩,
  ⟨3869934,4130270⟩,
  ⟨3869870,4130210⟩,
  ⟨3869807,4130150⟩,
  ⟨3869743,4130091⟩,
  ⟨3869679,4130031⟩,
  ⟨3869616,4129971⟩,
  ⟨3869552,4129911⟩,
  ⟨3869488,4129851⟩,
  ⟨3869425,4129792⟩,
  ⟨3869361,4129732⟩,
  ⟨3869297,4129672⟩,
  ⟨3869234,4129612⟩,
  ⟨3869170,4129553⟩,
  ⟨3869106,4129493⟩,
  ⟨3869043,4129433⟩,
  ⟨3868979,4129373⟩,
  ⟨3868915,4129314⟩,
  ⟨3868852,4129254⟩,
  ⟨3868788,4129194⟩,
  ⟨3868725,4129135⟩,
  ⟨3868661,4129075⟩,
  ⟨3868598,4129015⟩,
  ⟨3868534,4128955⟩,
  ⟨3868470,4128896⟩,
  ⟨3868407,4128836⟩,
  ⟨3868343,4128776⟩,
  ⟨3868280,4128717⟩
]

theorem screenA537900Block07680_07712 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07680 screenA537900Boundary07712 screenA537900Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7680 screenA537900Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07712_07744 : List CellEndpoint := [
  ⟨3868216,4128657⟩,
  ⟨3868153,4128598⟩,
  ⟨3868089,4128538⟩,
  ⟨3868026,4128478⟩,
  ⟨3867962,4128419⟩,
  ⟨3867899,4128359⟩,
  ⟨3867835,4128299⟩,
  ⟨3867772,4128240⟩,
  ⟨3867708,4128180⟩,
  ⟨3867645,4128121⟩,
  ⟨3867581,4128061⟩,
  ⟨3867518,4128002⟩,
  ⟨3867454,4127942⟩,
  ⟨3867391,4127882⟩,
  ⟨3867328,4127823⟩,
  ⟨3867264,4127763⟩,
  ⟨3867201,4127704⟩,
  ⟨3867137,4127644⟩,
  ⟨3867074,4127585⟩,
  ⟨3867010,4127525⟩,
  ⟨3866947,4127466⟩,
  ⟨3866884,4127406⟩,
  ⟨3866820,4127347⟩,
  ⟨3866757,4127287⟩,
  ⟨3866694,4127228⟩,
  ⟨3866630,4127168⟩,
  ⟨3866567,4127109⟩,
  ⟨3866504,4127049⟩,
  ⟨3866440,4126990⟩,
  ⟨3866377,4126931⟩,
  ⟨3866314,4126871⟩,
  ⟨3866250,4126812⟩
]

theorem screenA537900Block07712_07744 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07712 screenA537900Boundary07744 screenA537900Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7712 screenA537900Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07744_07776 : List CellEndpoint := [
  ⟨3866187,4126752⟩,
  ⟨3866124,4126693⟩,
  ⟨3866060,4126633⟩,
  ⟨3865997,4126574⟩,
  ⟨3865934,4126515⟩,
  ⟨3865871,4126455⟩,
  ⟨3865807,4126396⟩,
  ⟨3865744,4126336⟩,
  ⟨3865681,4126277⟩,
  ⟨3865618,4126218⟩,
  ⟨3865554,4126158⟩,
  ⟨3865491,4126099⟩,
  ⟨3865428,4126040⟩,
  ⟨3865365,4125980⟩,
  ⟨3865301,4125921⟩,
  ⟨3865238,4125862⟩,
  ⟨3865175,4125802⟩,
  ⟨3865112,4125743⟩,
  ⟨3865049,4125684⟩,
  ⟨3864986,4125625⟩,
  ⟨3864922,4125565⟩,
  ⟨3864859,4125506⟩,
  ⟨3864796,4125447⟩,
  ⟨3864733,4125387⟩,
  ⟨3864670,4125328⟩,
  ⟨3864607,4125269⟩,
  ⟨3864543,4125210⟩,
  ⟨3864480,4125150⟩,
  ⟨3864417,4125091⟩,
  ⟨3864354,4125032⟩,
  ⟨3864291,4124973⟩,
  ⟨3864228,4124914⟩
]

theorem screenA537900Block07744_07776 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07744 screenA537900Boundary07776 screenA537900Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7744 screenA537900Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07776_07808 : List CellEndpoint := [
  ⟨3864165,4124854⟩,
  ⟨3864102,4124795⟩,
  ⟨3864039,4124736⟩,
  ⟨3863976,4124677⟩,
  ⟨3863913,4124618⟩,
  ⟨3863850,4124559⟩,
  ⟨3863786,4124499⟩,
  ⟨3863723,4124440⟩,
  ⟨3863660,4124381⟩,
  ⟨3863597,4124322⟩,
  ⟨3863534,4124263⟩,
  ⟨3863471,4124204⟩,
  ⟨3863408,4124145⟩,
  ⟨3863345,4124085⟩,
  ⟨3863282,4124026⟩,
  ⟨3863219,4123967⟩,
  ⟨3863156,4123908⟩,
  ⟨3863093,4123849⟩,
  ⟨3863030,4123790⟩,
  ⟨3862968,4123731⟩,
  ⟨3862905,4123672⟩,
  ⟨3862842,4123613⟩,
  ⟨3862779,4123554⟩,
  ⟨3862716,4123495⟩,
  ⟨3862653,4123436⟩,
  ⟨3862590,4123377⟩,
  ⟨3862527,4123318⟩,
  ⟨3862464,4123259⟩,
  ⟨3862401,4123200⟩,
  ⟨3862338,4123141⟩,
  ⟨3862275,4123082⟩,
  ⟨3862213,4123023⟩
]

theorem screenA537900Block07776_07808 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07776 screenA537900Boundary07808 screenA537900Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7776 screenA537900Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07808_07840 : List CellEndpoint := [
  ⟨3862150,4122964⟩,
  ⟨3862087,4122905⟩,
  ⟨3862024,4122846⟩,
  ⟨3861961,4122787⟩,
  ⟨3861898,4122728⟩,
  ⟨3861836,4122669⟩,
  ⟨3861773,4122610⟩,
  ⟨3861710,4122551⟩,
  ⟨3861647,4122492⟩,
  ⟨3861584,4122433⟩,
  ⟨3861522,4122374⟩,
  ⟨3861459,4122315⟩,
  ⟨3861396,4122256⟩,
  ⟨3861333,4122197⟩,
  ⟨3861270,4122139⟩,
  ⟨3861208,4122080⟩,
  ⟨3861145,4122021⟩,
  ⟨3861082,4121962⟩,
  ⟨3861019,4121903⟩,
  ⟨3860957,4121844⟩,
  ⟨3860894,4121785⟩,
  ⟨3860831,4121726⟩,
  ⟨3860769,4121668⟩,
  ⟨3860706,4121609⟩,
  ⟨3860643,4121550⟩,
  ⟨3860581,4121491⟩,
  ⟨3860518,4121432⟩,
  ⟨3860455,4121374⟩,
  ⟨3860393,4121315⟩,
  ⟨3860330,4121256⟩,
  ⟨3860267,4121197⟩,
  ⟨3860205,4121138⟩
]

theorem screenA537900Block07808_07840 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07808 screenA537900Boundary07840 screenA537900Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7808 screenA537900Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07840_07872 : List CellEndpoint := [
  ⟨3860142,4121080⟩,
  ⟨3860079,4121021⟩,
  ⟨3860017,4120962⟩,
  ⟨3859954,4120903⟩,
  ⟨3859891,4120845⟩,
  ⟨3859829,4120786⟩,
  ⟨3859766,4120727⟩,
  ⟨3859704,4120668⟩,
  ⟨3859641,4120610⟩,
  ⟨3859578,4120551⟩,
  ⟨3859516,4120492⟩,
  ⟨3859453,4120434⟩,
  ⟨3859391,4120375⟩,
  ⟨3859328,4120316⟩,
  ⟨3859266,4120258⟩,
  ⟨3859203,4120199⟩,
  ⟨3859141,4120140⟩,
  ⟨3859078,4120082⟩,
  ⟨3859016,4120023⟩,
  ⟨3858953,4119964⟩,
  ⟨3858891,4119906⟩,
  ⟨3858828,4119847⟩,
  ⟨3858766,4119789⟩,
  ⟨3858703,4119730⟩,
  ⟨3858641,4119671⟩,
  ⟨3858578,4119613⟩,
  ⟨3858516,4119554⟩,
  ⟨3858453,4119496⟩,
  ⟨3858391,4119437⟩,
  ⟨3858328,4119378⟩,
  ⟨3858266,4119320⟩,
  ⟨3858203,4119261⟩
]

theorem screenA537900Block07840_07872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07840 screenA537900Boundary07872 screenA537900Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7840 screenA537900Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07872_07904 : List CellEndpoint := [
  ⟨3858141,4119203⟩,
  ⟨3858079,4119144⟩,
  ⟨3858016,4119086⟩,
  ⟨3857954,4119027⟩,
  ⟨3857891,4118969⟩,
  ⟨3857829,4118910⟩,
  ⟨3857767,4118852⟩,
  ⟨3857704,4118793⟩,
  ⟨3857642,4118735⟩,
  ⟨3857579,4118676⟩,
  ⟨3857517,4118618⟩,
  ⟨3857455,4118559⟩,
  ⟨3857392,4118501⟩,
  ⟨3857330,4118442⟩,
  ⟨3857268,4118384⟩,
  ⟨3857205,4118325⟩,
  ⟨3857143,4118267⟩,
  ⟨3857081,4118208⟩,
  ⟨3857018,4118150⟩,
  ⟨3856956,4118091⟩,
  ⟨3856894,4118033⟩,
  ⟨3856832,4117975⟩,
  ⟨3856769,4117916⟩,
  ⟨3856707,4117858⟩,
  ⟨3856645,4117799⟩,
  ⟨3856583,4117741⟩,
  ⟨3856520,4117683⟩,
  ⟨3856458,4117624⟩,
  ⟨3856396,4117566⟩,
  ⟨3856334,4117508⟩,
  ⟨3856271,4117449⟩,
  ⟨3856209,4117391⟩
]

theorem screenA537900Block07872_07904 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07872 screenA537900Boundary07904 screenA537900Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7872 screenA537900Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07904_07936 : List CellEndpoint := [
  ⟨3856147,4117333⟩,
  ⟨3856085,4117274⟩,
  ⟨3856023,4117216⟩,
  ⟨3855960,4117158⟩,
  ⟨3855898,4117099⟩,
  ⟨3855836,4117041⟩,
  ⟨3855774,4116983⟩,
  ⟨3855712,4116924⟩,
  ⟨3855650,4116866⟩,
  ⟨3855587,4116808⟩,
  ⟨3855525,4116750⟩,
  ⟨3855463,4116691⟩,
  ⟨3855401,4116633⟩,
  ⟨3855339,4116575⟩,
  ⟨3855277,4116516⟩,
  ⟨3855215,4116458⟩,
  ⟨3855153,4116400⟩,
  ⟨3855090,4116342⟩,
  ⟨3855028,4116284⟩,
  ⟨3854966,4116225⟩,
  ⟨3854904,4116167⟩,
  ⟨3854842,4116109⟩,
  ⟨3854780,4116051⟩,
  ⟨3854718,4115993⟩,
  ⟨3854656,4115934⟩,
  ⟨3854594,4115876⟩,
  ⟨3854532,4115818⟩,
  ⟨3854470,4115760⟩,
  ⟨3854408,4115702⟩,
  ⟨3854346,4115644⟩,
  ⟨3854284,4115585⟩,
  ⟨3854222,4115527⟩
]

theorem screenA537900Block07904_07936 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07904 screenA537900Boundary07936 screenA537900Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7904 screenA537900Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07936_07968 : List CellEndpoint := [
  ⟨3854160,4115469⟩,
  ⟨3854098,4115411⟩,
  ⟨3854036,4115353⟩,
  ⟨3853974,4115295⟩,
  ⟨3853912,4115237⟩,
  ⟨3853850,4115179⟩,
  ⟨3853788,4115121⟩,
  ⟨3853726,4115062⟩,
  ⟨3853664,4115004⟩,
  ⟨3853602,4114946⟩,
  ⟨3853540,4114888⟩,
  ⟨3853478,4114830⟩,
  ⟨3853417,4114772⟩,
  ⟨3853355,4114714⟩,
  ⟨3853293,4114656⟩,
  ⟨3853231,4114598⟩,
  ⟨3853169,4114540⟩,
  ⟨3853107,4114482⟩,
  ⟨3853045,4114424⟩,
  ⟨3852983,4114366⟩,
  ⟨3852922,4114308⟩,
  ⟨3852860,4114250⟩,
  ⟨3852798,4114192⟩,
  ⟨3852736,4114134⟩,
  ⟨3852674,4114076⟩,
  ⟨3852612,4114018⟩,
  ⟨3852550,4113960⟩,
  ⟨3852489,4113902⟩,
  ⟨3852427,4113844⟩,
  ⟨3852365,4113786⟩,
  ⟨3852303,4113728⟩,
  ⟨3852242,4113670⟩
]

theorem screenA537900Block07936_07968 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07936 screenA537900Boundary07968 screenA537900Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7936 screenA537900Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07968_08000 : List CellEndpoint := [
  ⟨3852180,4113613⟩,
  ⟨3852118,4113555⟩,
  ⟨3852056,4113497⟩,
  ⟨3851994,4113439⟩,
  ⟨3851933,4113381⟩,
  ⟨3851871,4113323⟩,
  ⟨3851809,4113265⟩,
  ⟨3851747,4113207⟩,
  ⟨3851686,4113149⟩,
  ⟨3851624,4113092⟩,
  ⟨3851562,4113034⟩,
  ⟨3851501,4112976⟩,
  ⟨3851439,4112918⟩,
  ⟨3851377,4112860⟩,
  ⟨3851316,4112802⟩,
  ⟨3851254,4112745⟩,
  ⟨3851192,4112687⟩,
  ⟨3851130,4112629⟩,
  ⟨3851069,4112571⟩,
  ⟨3851007,4112513⟩,
  ⟨3850945,4112456⟩,
  ⟨3850884,4112398⟩,
  ⟨3850822,4112340⟩,
  ⟨3850761,4112282⟩,
  ⟨3850699,4112224⟩,
  ⟨3850637,4112167⟩,
  ⟨3850576,4112109⟩,
  ⟨3850514,4112051⟩,
  ⟨3850452,4111993⟩,
  ⟨3850391,4111936⟩,
  ⟨3850329,4111878⟩,
  ⟨3850268,4111820⟩
]

theorem screenA537900Block07968_08000 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07968 screenA537900Boundary08000 screenA537900Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7968 screenA537900Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08000_08032 : List CellEndpoint := [
  ⟨3850206,4111763⟩,
  ⟨3850145,4111705⟩,
  ⟨3850083,4111647⟩,
  ⟨3850021,4111590⟩,
  ⟨3849960,4111532⟩,
  ⟨3849898,4111474⟩,
  ⟨3849837,4111416⟩,
  ⟨3849775,4111359⟩,
  ⟨3849714,4111301⟩,
  ⟨3849652,4111244⟩,
  ⟨3849591,4111186⟩,
  ⟨3849529,4111128⟩,
  ⟨3849468,4111071⟩,
  ⟨3849406,4111013⟩,
  ⟨3849345,4110955⟩,
  ⟨3849283,4110898⟩,
  ⟨3849222,4110840⟩,
  ⟨3849160,4110783⟩,
  ⟨3849099,4110725⟩,
  ⟨3849038,4110667⟩,
  ⟨3848976,4110610⟩,
  ⟨3848915,4110552⟩,
  ⟨3848853,4110495⟩,
  ⟨3848792,4110437⟩,
  ⟨3848730,4110380⟩,
  ⟨3848669,4110322⟩,
  ⟨3848608,4110264⟩,
  ⟨3848546,4110207⟩,
  ⟨3848485,4110149⟩,
  ⟨3848423,4110092⟩,
  ⟨3848362,4110034⟩,
  ⟨3848301,4109977⟩
]

theorem screenA537900Block08000_08032 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08000 screenA537900Boundary08032 screenA537900Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8000 screenA537900Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08032_08064 : List CellEndpoint := [
  ⟨3848239,4109919⟩,
  ⟨3848178,4109862⟩,
  ⟨3848117,4109804⟩,
  ⟨3848055,4109747⟩,
  ⟨3847994,4109689⟩,
  ⟨3847933,4109632⟩,
  ⟨3847871,4109574⟩,
  ⟨3847810,4109517⟩,
  ⟨3847749,4109460⟩,
  ⟨3847687,4109402⟩,
  ⟨3847626,4109345⟩,
  ⟨3847565,4109287⟩,
  ⟨3847504,4109230⟩,
  ⟨3847442,4109172⟩,
  ⟨3847381,4109115⟩,
  ⟨3847320,4109058⟩,
  ⟨3847259,4109000⟩,
  ⟨3847197,4108943⟩,
  ⟨3847136,4108885⟩,
  ⟨3847075,4108828⟩,
  ⟨3847014,4108771⟩,
  ⟨3846952,4108713⟩,
  ⟨3846891,4108656⟩,
  ⟨3846830,4108599⟩,
  ⟨3846769,4108541⟩,
  ⟨3846708,4108484⟩,
  ⟨3846646,4108426⟩,
  ⟨3846585,4108369⟩,
  ⟨3846524,4108312⟩,
  ⟨3846463,4108255⟩,
  ⟨3846402,4108197⟩,
  ⟨3846341,4108140⟩
]

theorem screenA537900Block08032_08064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08032 screenA537900Boundary08064 screenA537900Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8032 screenA537900Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08064_08096 : List CellEndpoint := [
  ⟨3846279,4108083⟩,
  ⟨3846218,4108025⟩,
  ⟨3846157,4107968⟩,
  ⟨3846096,4107911⟩,
  ⟨3846035,4107853⟩,
  ⟨3845974,4107796⟩,
  ⟨3845913,4107739⟩,
  ⟨3845852,4107682⟩,
  ⟨3845790,4107624⟩,
  ⟨3845729,4107567⟩,
  ⟨3845668,4107510⟩,
  ⟨3845607,4107453⟩,
  ⟨3845546,4107396⟩,
  ⟨3845485,4107338⟩,
  ⟨3845424,4107281⟩,
  ⟨3845363,4107224⟩,
  ⟨3845302,4107167⟩,
  ⟨3845241,4107109⟩,
  ⟨3845180,4107052⟩,
  ⟨3845119,4106995⟩,
  ⟨3845058,4106938⟩,
  ⟨3844997,4106881⟩,
  ⟨3844936,4106824⟩,
  ⟨3844875,4106766⟩,
  ⟨3844814,4106709⟩,
  ⟨3844753,4106652⟩,
  ⟨3844692,4106595⟩,
  ⟨3844631,4106538⟩,
  ⟨3844570,4106481⟩,
  ⟨3844509,4106424⟩,
  ⟨3844448,4106367⟩,
  ⟨3844387,4106310⟩
]

theorem screenA537900Block08064_08096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08064 screenA537900Boundary08096 screenA537900Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8064 screenA537900Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08096_08128 : List CellEndpoint := [
  ⟨3844326,4106252⟩,
  ⟨3844265,4106195⟩,
  ⟨3844204,4106138⟩,
  ⟨3844143,4106081⟩,
  ⟨3844082,4106024⟩,
  ⟨3844021,4105967⟩,
  ⟨3843960,4105910⟩,
  ⟨3843899,4105853⟩,
  ⟨3843839,4105796⟩,
  ⟨3843778,4105739⟩,
  ⟨3843717,4105682⟩,
  ⟨3843656,4105625⟩,
  ⟨3843595,4105568⟩,
  ⟨3843534,4105511⟩,
  ⟨3843473,4105454⟩,
  ⟨3843412,4105397⟩,
  ⟨3843352,4105340⟩,
  ⟨3843291,4105283⟩,
  ⟨3843230,4105226⟩,
  ⟨3843169,4105169⟩,
  ⟨3843108,4105112⟩,
  ⟨3843047,4105055⟩,
  ⟨3842987,4104998⟩,
  ⟨3842926,4104941⟩,
  ⟨3842865,4104884⟩,
  ⟨3842804,4104827⟩,
  ⟨3842743,4104770⟩,
  ⟨3842683,4104713⟩,
  ⟨3842622,4104656⟩,
  ⟨3842561,4104599⟩,
  ⟨3842500,4104542⟩,
  ⟨3842440,4104486⟩
]

theorem screenA537900Block08096_08128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08096 screenA537900Boundary08128 screenA537900Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8096 screenA537900Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08128_08160 : List CellEndpoint := [
  ⟨3842379,4104429⟩,
  ⟨3842318,4104372⟩,
  ⟨3842257,4104315⟩,
  ⟨3842197,4104258⟩,
  ⟨3842136,4104201⟩,
  ⟨3842075,4104144⟩,
  ⟨3842015,4104087⟩,
  ⟨3841954,4104031⟩,
  ⟨3841893,4103974⟩,
  ⟨3841832,4103917⟩,
  ⟨3841772,4103860⟩,
  ⟨3841711,4103803⟩,
  ⟨3841650,4103746⟩,
  ⟨3841590,4103690⟩,
  ⟨3841529,4103633⟩,
  ⟨3841468,4103576⟩,
  ⟨3841408,4103519⟩,
  ⟨3841347,4103462⟩,
  ⟨3841287,4103406⟩,
  ⟨3841226,4103349⟩,
  ⟨3841165,4103292⟩,
  ⟨3841105,4103235⟩,
  ⟨3841044,4103179⟩,
  ⟨3840984,4103122⟩,
  ⟨3840923,4103065⟩,
  ⟨3840862,4103008⟩,
  ⟨3840802,4102952⟩,
  ⟨3840741,4102895⟩,
  ⟨3840681,4102838⟩,
  ⟨3840620,4102782⟩,
  ⟨3840560,4102725⟩,
  ⟨3840499,4102668⟩
]

theorem screenA537900Block08128_08160 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08128 screenA537900Boundary08160 screenA537900Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8128 screenA537900Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows08160_08192 : List CellEndpoint := [
  ⟨3840439,4102611⟩,
  ⟨3840378,4102555⟩,
  ⟨3840317,4102498⟩,
  ⟨3840257,4102441⟩,
  ⟨3840196,4102385⟩,
  ⟨3840136,4102328⟩,
  ⟨3840075,4102271⟩,
  ⟨3840015,4102215⟩,
  ⟨3839954,4102158⟩,
  ⟨3839894,4102101⟩,
  ⟨3839834,4102045⟩,
  ⟨3839773,4101988⟩,
  ⟨3839713,4101932⟩,
  ⟨3839652,4101875⟩,
  ⟨3839592,4101818⟩,
  ⟨3839531,4101762⟩,
  ⟨3839471,4101705⟩,
  ⟨3839410,4101649⟩,
  ⟨3839350,4101592⟩,
  ⟨3839290,4101535⟩,
  ⟨3839229,4101479⟩,
  ⟨3839169,4101422⟩,
  ⟨3839108,4101366⟩,
  ⟨3839048,4101309⟩,
  ⟨3838988,4101253⟩,
  ⟨3838927,4101196⟩,
  ⟨3838867,4101140⟩,
  ⟨3838806,4101083⟩,
  ⟨3838746,4101027⟩,
  ⟨3838686,4100970⟩,
  ⟨3838625,4100914⟩,
  ⟨3838565,4100857⟩
]

theorem screenA537900Block08160_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08160 screenA537900Boundary08192 screenA537900Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 8160 screenA537900Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07680_07744 : List CellEndpoint := screenA537900Rows07680_07712++screenA537900Rows07712_07744
theorem screenA537900Block07680_07744 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07680 screenA537900Boundary07744 screenA537900Rows07680_07744 :=
  screenA537900Block07680_07712.append screenA537900Block07712_07744

def screenA537900Rows07744_07808 : List CellEndpoint := screenA537900Rows07744_07776++screenA537900Rows07776_07808
theorem screenA537900Block07744_07808 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07744 screenA537900Boundary07808 screenA537900Rows07744_07808 :=
  screenA537900Block07744_07776.append screenA537900Block07776_07808

def screenA537900Rows07680_07808 : List CellEndpoint := screenA537900Rows07680_07744++screenA537900Rows07744_07808
theorem screenA537900Block07680_07808 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07680 screenA537900Boundary07808 screenA537900Rows07680_07808 :=
  screenA537900Block07680_07744.append screenA537900Block07744_07808

def screenA537900Rows07808_07872 : List CellEndpoint := screenA537900Rows07808_07840++screenA537900Rows07840_07872
theorem screenA537900Block07808_07872 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07808 screenA537900Boundary07872 screenA537900Rows07808_07872 :=
  screenA537900Block07808_07840.append screenA537900Block07840_07872

def screenA537900Rows07872_07936 : List CellEndpoint := screenA537900Rows07872_07904++screenA537900Rows07904_07936
theorem screenA537900Block07872_07936 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07872 screenA537900Boundary07936 screenA537900Rows07872_07936 :=
  screenA537900Block07872_07904.append screenA537900Block07904_07936

def screenA537900Rows07808_07936 : List CellEndpoint := screenA537900Rows07808_07872++screenA537900Rows07872_07936
theorem screenA537900Block07808_07936 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07808 screenA537900Boundary07936 screenA537900Rows07808_07936 :=
  screenA537900Block07808_07872.append screenA537900Block07872_07936

def screenA537900Rows07680_07936 : List CellEndpoint := screenA537900Rows07680_07808++screenA537900Rows07808_07936
theorem screenA537900Block07680_07936 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07680 screenA537900Boundary07936 screenA537900Rows07680_07936 :=
  screenA537900Block07680_07808.append screenA537900Block07808_07936

def screenA537900Rows07936_08000 : List CellEndpoint := screenA537900Rows07936_07968++screenA537900Rows07968_08000
theorem screenA537900Block07936_08000 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07936 screenA537900Boundary08000 screenA537900Rows07936_08000 :=
  screenA537900Block07936_07968.append screenA537900Block07968_08000

def screenA537900Rows08000_08064 : List CellEndpoint := screenA537900Rows08000_08032++screenA537900Rows08032_08064
theorem screenA537900Block08000_08064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08000 screenA537900Boundary08064 screenA537900Rows08000_08064 :=
  screenA537900Block08000_08032.append screenA537900Block08032_08064

def screenA537900Rows07936_08064 : List CellEndpoint := screenA537900Rows07936_08000++screenA537900Rows08000_08064
theorem screenA537900Block07936_08064 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07936 screenA537900Boundary08064 screenA537900Rows07936_08064 :=
  screenA537900Block07936_08000.append screenA537900Block08000_08064

def screenA537900Rows08064_08128 : List CellEndpoint := screenA537900Rows08064_08096++screenA537900Rows08096_08128
theorem screenA537900Block08064_08128 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08064 screenA537900Boundary08128 screenA537900Rows08064_08128 :=
  screenA537900Block08064_08096.append screenA537900Block08096_08128

def screenA537900Rows08128_08192 : List CellEndpoint := screenA537900Rows08128_08160++screenA537900Rows08160_08192
theorem screenA537900Block08128_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08128 screenA537900Boundary08192 screenA537900Rows08128_08192 :=
  screenA537900Block08128_08160.append screenA537900Block08160_08192

def screenA537900Rows08064_08192 : List CellEndpoint := screenA537900Rows08064_08128++screenA537900Rows08128_08192
theorem screenA537900Block08064_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08064 screenA537900Boundary08192 screenA537900Rows08064_08192 :=
  screenA537900Block08064_08128.append screenA537900Block08128_08192

def screenA537900Rows07936_08192 : List CellEndpoint := screenA537900Rows07936_08064++screenA537900Rows08064_08192
theorem screenA537900Block07936_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07936 screenA537900Boundary08192 screenA537900Rows07936_08192 :=
  screenA537900Block07936_08064.append screenA537900Block08064_08192

def screenA537900Rows07680_08192 : List CellEndpoint := screenA537900Rows07680_07936++screenA537900Rows07936_08192
theorem screenA537900Block07680_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07680 screenA537900Boundary08192 screenA537900Rows07680_08192 :=
  screenA537900Block07680_07936.append screenA537900Block07936_08192

end V8.RealModel.ScreenGrid
