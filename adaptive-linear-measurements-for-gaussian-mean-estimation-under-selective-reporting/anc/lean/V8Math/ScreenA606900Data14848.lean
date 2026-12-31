import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows14848_14880 : List CellEndpoint := [
  ⟨3561615,3846647⟩,
  ⟨3561578,3846614⟩,
  ⟨3561541,3846581⟩,
  ⟨3561504,3846548⟩,
  ⟨3561468,3846515⟩,
  ⟨3561431,3846482⟩,
  ⟨3561394,3846449⟩,
  ⟨3561357,3846416⟩,
  ⟨3561320,3846383⟩,
  ⟨3561283,3846350⟩,
  ⟨3561247,3846317⟩,
  ⟨3561210,3846284⟩,
  ⟨3561173,3846251⟩,
  ⟨3561136,3846218⟩,
  ⟨3561099,3846185⟩,
  ⟨3561062,3846152⟩,
  ⟨3561025,3846119⟩,
  ⟨3560989,3846086⟩,
  ⟨3560952,3846053⟩,
  ⟨3560915,3846020⟩,
  ⟨3560878,3845987⟩,
  ⟨3560841,3845954⟩,
  ⟨3560805,3845921⟩,
  ⟨3560768,3845888⟩,
  ⟨3560731,3845855⟩,
  ⟨3560694,3845823⟩,
  ⟨3560657,3845790⟩,
  ⟨3560621,3845757⟩,
  ⟨3560584,3845724⟩,
  ⟨3560547,3845691⟩,
  ⟨3560510,3845658⟩,
  ⟨3560473,3845625⟩
]

theorem screenA606900Block14848_14880 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14848 screenA606900Boundary14880 screenA606900Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14848 screenA606900Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14880_14912 : List CellEndpoint := [
  ⟨3560436,3845592⟩,
  ⟨3560400,3845559⟩,
  ⟨3560363,3845526⟩,
  ⟨3560326,3845493⟩,
  ⟨3560289,3845460⟩,
  ⟨3560253,3845427⟩,
  ⟨3560216,3845394⟩,
  ⟨3560179,3845361⟩,
  ⟨3560142,3845328⟩,
  ⟨3560105,3845295⟩,
  ⟨3560069,3845262⟩,
  ⟨3560032,3845229⟩,
  ⟨3559995,3845196⟩,
  ⟨3559958,3845164⟩,
  ⟨3559922,3845131⟩,
  ⟨3559885,3845098⟩,
  ⟨3559848,3845065⟩,
  ⟨3559811,3845032⟩,
  ⟨3559774,3844999⟩,
  ⟨3559738,3844966⟩,
  ⟨3559701,3844933⟩,
  ⟨3559664,3844900⟩,
  ⟨3559627,3844867⟩,
  ⟨3559591,3844834⟩,
  ⟨3559554,3844801⟩,
  ⟨3559517,3844769⟩,
  ⟨3559480,3844736⟩,
  ⟨3559444,3844703⟩,
  ⟨3559407,3844670⟩,
  ⟨3559370,3844637⟩,
  ⟨3559333,3844604⟩,
  ⟨3559297,3844571⟩
]

theorem screenA606900Block14880_14912 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14880 screenA606900Boundary14912 screenA606900Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14880 screenA606900Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14912_14944 : List CellEndpoint := [
  ⟨3559260,3844538⟩,
  ⟨3559223,3844505⟩,
  ⟨3559187,3844472⟩,
  ⟨3559150,3844440⟩,
  ⟨3559113,3844407⟩,
  ⟨3559076,3844374⟩,
  ⟨3559040,3844341⟩,
  ⟨3559003,3844308⟩,
  ⟨3558966,3844275⟩,
  ⟨3558929,3844242⟩,
  ⟨3558893,3844209⟩,
  ⟨3558856,3844177⟩,
  ⟨3558819,3844144⟩,
  ⟨3558783,3844111⟩,
  ⟨3558746,3844078⟩,
  ⟨3558709,3844045⟩,
  ⟨3558672,3844012⟩,
  ⟨3558636,3843979⟩,
  ⟨3558599,3843946⟩,
  ⟨3558562,3843914⟩,
  ⟨3558526,3843881⟩,
  ⟨3558489,3843848⟩,
  ⟨3558452,3843815⟩,
  ⟨3558416,3843782⟩,
  ⟨3558379,3843749⟩,
  ⟨3558342,3843717⟩,
  ⟨3558305,3843684⟩,
  ⟨3558269,3843651⟩,
  ⟨3558232,3843618⟩,
  ⟨3558195,3843585⟩,
  ⟨3558159,3843552⟩,
  ⟨3558122,3843520⟩
]

theorem screenA606900Block14912_14944 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14912 screenA606900Boundary14944 screenA606900Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14912 screenA606900Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14944_14976 : List CellEndpoint := [
  ⟨3558085,3843487⟩,
  ⟨3558049,3843454⟩,
  ⟨3558012,3843421⟩,
  ⟨3557975,3843388⟩,
  ⟨3557939,3843355⟩,
  ⟨3557902,3843323⟩,
  ⟨3557865,3843290⟩,
  ⟨3557829,3843257⟩,
  ⟨3557792,3843224⟩,
  ⟨3557755,3843191⟩,
  ⟨3557719,3843158⟩,
  ⟨3557682,3843126⟩,
  ⟨3557645,3843093⟩,
  ⟨3557609,3843060⟩,
  ⟨3557572,3843027⟩,
  ⟨3557535,3842994⟩,
  ⟨3557499,3842962⟩,
  ⟨3557462,3842929⟩,
  ⟨3557426,3842896⟩,
  ⟨3557389,3842863⟩,
  ⟨3557352,3842830⟩,
  ⟨3557316,3842798⟩,
  ⟨3557279,3842765⟩,
  ⟨3557242,3842732⟩,
  ⟨3557206,3842699⟩,
  ⟨3557169,3842667⟩,
  ⟨3557132,3842634⟩,
  ⟨3557096,3842601⟩,
  ⟨3557059,3842568⟩,
  ⟨3557023,3842535⟩,
  ⟨3556986,3842503⟩,
  ⟨3556949,3842470⟩
]

theorem screenA606900Block14944_14976 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14944 screenA606900Boundary14976 screenA606900Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14944 screenA606900Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14976_15008 : List CellEndpoint := [
  ⟨3556913,3842437⟩,
  ⟨3556876,3842404⟩,
  ⟨3556840,3842372⟩,
  ⟨3556803,3842339⟩,
  ⟨3556766,3842306⟩,
  ⟨3556730,3842273⟩,
  ⟨3556693,3842241⟩,
  ⟨3556657,3842208⟩,
  ⟨3556620,3842175⟩,
  ⟨3556583,3842142⟩,
  ⟨3556547,3842110⟩,
  ⟨3556510,3842077⟩,
  ⟨3556474,3842044⟩,
  ⟨3556437,3842011⟩,
  ⟨3556400,3841979⟩,
  ⟨3556364,3841946⟩,
  ⟨3556327,3841913⟩,
  ⟨3556291,3841880⟩,
  ⟨3556254,3841848⟩,
  ⟨3556217,3841815⟩,
  ⟨3556181,3841782⟩,
  ⟨3556144,3841749⟩,
  ⟨3556108,3841717⟩,
  ⟨3556071,3841684⟩,
  ⟨3556035,3841651⟩,
  ⟨3555998,3841619⟩,
  ⟨3555961,3841586⟩,
  ⟨3555925,3841553⟩,
  ⟨3555888,3841520⟩,
  ⟨3555852,3841488⟩,
  ⟨3555815,3841455⟩,
  ⟨3555779,3841422⟩
]

theorem screenA606900Block14976_15008 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14976 screenA606900Boundary15008 screenA606900Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14976 screenA606900Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15008_15040 : List CellEndpoint := [
  ⟨3555742,3841390⟩,
  ⟨3555705,3841357⟩,
  ⟨3555669,3841324⟩,
  ⟨3555632,3841291⟩,
  ⟨3555596,3841259⟩,
  ⟨3555559,3841226⟩,
  ⟨3555523,3841193⟩,
  ⟨3555486,3841161⟩,
  ⟨3555450,3841128⟩,
  ⟨3555413,3841095⟩,
  ⟨3555377,3841063⟩,
  ⟨3555340,3841030⟩,
  ⟨3555304,3840997⟩,
  ⟨3555267,3840965⟩,
  ⟨3555230,3840932⟩,
  ⟨3555194,3840899⟩,
  ⟨3555157,3840867⟩,
  ⟨3555121,3840834⟩,
  ⟨3555084,3840801⟩,
  ⟨3555048,3840769⟩,
  ⟨3555011,3840736⟩,
  ⟨3554975,3840703⟩,
  ⟨3554938,3840671⟩,
  ⟨3554902,3840638⟩,
  ⟨3554865,3840605⟩,
  ⟨3554829,3840573⟩,
  ⟨3554792,3840540⟩,
  ⟨3554756,3840507⟩,
  ⟨3554719,3840475⟩,
  ⟨3554683,3840442⟩,
  ⟨3554646,3840409⟩,
  ⟨3554610,3840377⟩
]

theorem screenA606900Block15008_15040 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15008 screenA606900Boundary15040 screenA606900Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15008 screenA606900Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15040_15072 : List CellEndpoint := [
  ⟨3554573,3840344⟩,
  ⟨3554537,3840311⟩,
  ⟨3554500,3840279⟩,
  ⟨3554464,3840246⟩,
  ⟨3554427,3840213⟩,
  ⟨3554391,3840181⟩,
  ⟨3554354,3840148⟩,
  ⟨3554318,3840116⟩,
  ⟨3554281,3840083⟩,
  ⟨3554245,3840050⟩,
  ⟨3554208,3840018⟩,
  ⟨3554172,3839985⟩,
  ⟨3554136,3839952⟩,
  ⟨3554099,3839920⟩,
  ⟨3554063,3839887⟩,
  ⟨3554026,3839855⟩,
  ⟨3553990,3839822⟩,
  ⟨3553953,3839789⟩,
  ⟨3553917,3839757⟩,
  ⟨3553880,3839724⟩,
  ⟨3553844,3839692⟩,
  ⟨3553807,3839659⟩,
  ⟨3553771,3839626⟩,
  ⟨3553735,3839594⟩,
  ⟨3553698,3839561⟩,
  ⟨3553662,3839529⟩,
  ⟨3553625,3839496⟩,
  ⟨3553589,3839463⟩,
  ⟨3553552,3839431⟩,
  ⟨3553516,3839398⟩,
  ⟨3553479,3839366⟩,
  ⟨3553443,3839333⟩
]

theorem screenA606900Block15040_15072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15040 screenA606900Boundary15072 screenA606900Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15040 screenA606900Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15072_15104 : List CellEndpoint := [
  ⟨3553407,3839300⟩,
  ⟨3553370,3839268⟩,
  ⟨3553334,3839235⟩,
  ⟨3553297,3839203⟩,
  ⟨3553261,3839170⟩,
  ⟨3553224,3839137⟩,
  ⟨3553188,3839105⟩,
  ⟨3553152,3839072⟩,
  ⟨3553115,3839040⟩,
  ⟨3553079,3839007⟩,
  ⟨3553042,3838975⟩,
  ⟨3553006,3838942⟩,
  ⟨3552970,3838910⟩,
  ⟨3552933,3838877⟩,
  ⟨3552897,3838844⟩,
  ⟨3552860,3838812⟩,
  ⟨3552824,3838779⟩,
  ⟨3552788,3838747⟩,
  ⟨3552751,3838714⟩,
  ⟨3552715,3838682⟩,
  ⟨3552678,3838649⟩,
  ⟨3552642,3838617⟩,
  ⟨3552606,3838584⟩,
  ⟨3552569,3838551⟩,
  ⟨3552533,3838519⟩,
  ⟨3552496,3838486⟩,
  ⟨3552460,3838454⟩,
  ⟨3552424,3838421⟩,
  ⟨3552387,3838389⟩,
  ⟨3552351,3838356⟩,
  ⟨3552315,3838324⟩,
  ⟨3552278,3838291⟩
]

theorem screenA606900Block15072_15104 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15072 screenA606900Boundary15104 screenA606900Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15072 screenA606900Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15104_15136 : List CellEndpoint := [
  ⟨3552242,3838259⟩,
  ⟨3552205,3838226⟩,
  ⟨3552169,3838194⟩,
  ⟨3552133,3838161⟩,
  ⟨3552096,3838129⟩,
  ⟨3552060,3838096⟩,
  ⟨3552024,3838064⟩,
  ⟨3551987,3838031⟩,
  ⟨3551951,3837999⟩,
  ⟨3551915,3837966⟩,
  ⟨3551878,3837934⟩,
  ⟨3551842,3837901⟩,
  ⟨3551805,3837869⟩,
  ⟨3551769,3837836⟩,
  ⟨3551733,3837804⟩,
  ⟨3551696,3837771⟩,
  ⟨3551660,3837739⟩,
  ⟨3551624,3837706⟩,
  ⟨3551587,3837674⟩,
  ⟨3551551,3837641⟩,
  ⟨3551515,3837609⟩,
  ⟨3551478,3837576⟩,
  ⟨3551442,3837544⟩,
  ⟨3551406,3837511⟩,
  ⟨3551369,3837479⟩,
  ⟨3551333,3837446⟩,
  ⟨3551297,3837414⟩,
  ⟨3551260,3837381⟩,
  ⟨3551224,3837349⟩,
  ⟨3551188,3837316⟩,
  ⟨3551151,3837284⟩,
  ⟨3551115,3837251⟩
]

theorem screenA606900Block15104_15136 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15104 screenA606900Boundary15136 screenA606900Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15104 screenA606900Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15136_15168 : List CellEndpoint := [
  ⟨3551079,3837219⟩,
  ⟨3551042,3837187⟩,
  ⟨3551006,3837154⟩,
  ⟨3550970,3837122⟩,
  ⟨3550934,3837089⟩,
  ⟨3550897,3837057⟩,
  ⟨3550861,3837024⟩,
  ⟨3550825,3836992⟩,
  ⟨3550788,3836959⟩,
  ⟨3550752,3836927⟩,
  ⟨3550716,3836895⟩,
  ⟨3550679,3836862⟩,
  ⟨3550643,3836830⟩,
  ⟨3550607,3836797⟩,
  ⟨3550571,3836765⟩,
  ⟨3550534,3836732⟩,
  ⟨3550498,3836700⟩,
  ⟨3550462,3836667⟩,
  ⟨3550425,3836635⟩,
  ⟨3550389,3836603⟩,
  ⟨3550353,3836570⟩,
  ⟨3550317,3836538⟩,
  ⟨3550280,3836505⟩,
  ⟨3550244,3836473⟩,
  ⟨3550208,3836441⟩,
  ⟨3550172,3836408⟩,
  ⟨3550135,3836376⟩,
  ⟨3550099,3836343⟩,
  ⟨3550063,3836311⟩,
  ⟨3550026,3836278⟩,
  ⟨3549990,3836246⟩,
  ⟨3549954,3836214⟩
]

theorem screenA606900Block15136_15168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15136 screenA606900Boundary15168 screenA606900Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15136 screenA606900Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15168_15200 : List CellEndpoint := [
  ⟨3549918,3836181⟩,
  ⟨3549881,3836149⟩,
  ⟨3549845,3836116⟩,
  ⟨3549809,3836084⟩,
  ⟨3549773,3836052⟩,
  ⟨3549736,3836019⟩,
  ⟨3549700,3835987⟩,
  ⟨3549664,3835955⟩,
  ⟨3549628,3835922⟩,
  ⟨3549592,3835890⟩,
  ⟨3549555,3835857⟩,
  ⟨3549519,3835825⟩,
  ⟨3549483,3835793⟩,
  ⟨3549447,3835760⟩,
  ⟨3549410,3835728⟩,
  ⟨3549374,3835695⟩,
  ⟨3549338,3835663⟩,
  ⟨3549302,3835631⟩,
  ⟨3549265,3835598⟩,
  ⟨3549229,3835566⟩,
  ⟨3549193,3835534⟩,
  ⟨3549157,3835501⟩,
  ⟨3549121,3835469⟩,
  ⟨3549084,3835437⟩,
  ⟨3549048,3835404⟩,
  ⟨3549012,3835372⟩,
  ⟨3548976,3835340⟩,
  ⟨3548940,3835307⟩,
  ⟨3548903,3835275⟩,
  ⟨3548867,3835242⟩,
  ⟨3548831,3835210⟩,
  ⟨3548795,3835178⟩
]

theorem screenA606900Block15168_15200 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15168 screenA606900Boundary15200 screenA606900Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15168 screenA606900Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15200_15232 : List CellEndpoint := [
  ⟨3548759,3835145⟩,
  ⟨3548722,3835113⟩,
  ⟨3548686,3835081⟩,
  ⟨3548650,3835048⟩,
  ⟨3548614,3835016⟩,
  ⟨3548578,3834984⟩,
  ⟨3548541,3834951⟩,
  ⟨3548505,3834919⟩,
  ⟨3548469,3834887⟩,
  ⟨3548433,3834854⟩,
  ⟨3548397,3834822⟩,
  ⟨3548361,3834790⟩,
  ⟨3548324,3834758⟩,
  ⟨3548288,3834725⟩,
  ⟨3548252,3834693⟩,
  ⟨3548216,3834661⟩,
  ⟨3548180,3834628⟩,
  ⟨3548144,3834596⟩,
  ⟨3548107,3834564⟩,
  ⟨3548071,3834531⟩,
  ⟨3548035,3834499⟩,
  ⟨3547999,3834467⟩,
  ⟨3547963,3834434⟩,
  ⟨3547927,3834402⟩,
  ⟨3547891,3834370⟩,
  ⟨3547854,3834338⟩,
  ⟨3547818,3834305⟩,
  ⟨3547782,3834273⟩,
  ⟨3547746,3834241⟩,
  ⟨3547710,3834208⟩,
  ⟨3547674,3834176⟩,
  ⟨3547638,3834144⟩
]

theorem screenA606900Block15200_15232 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15200 screenA606900Boundary15232 screenA606900Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15200 screenA606900Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15232_15264 : List CellEndpoint := [
  ⟨3547601,3834112⟩,
  ⟨3547565,3834079⟩,
  ⟨3547529,3834047⟩,
  ⟨3547493,3834015⟩,
  ⟨3547457,3833982⟩,
  ⟨3547421,3833950⟩,
  ⟨3547385,3833918⟩,
  ⟨3547349,3833886⟩,
  ⟨3547313,3833853⟩,
  ⟨3547276,3833821⟩,
  ⟨3547240,3833789⟩,
  ⟨3547204,3833757⟩,
  ⟨3547168,3833724⟩,
  ⟨3547132,3833692⟩,
  ⟨3547096,3833660⟩,
  ⟨3547060,3833628⟩,
  ⟨3547024,3833595⟩,
  ⟨3546987,3833563⟩,
  ⟨3546951,3833531⟩,
  ⟨3546915,3833499⟩,
  ⟨3546879,3833466⟩,
  ⟨3546843,3833434⟩,
  ⟨3546807,3833402⟩,
  ⟨3546771,3833370⟩,
  ⟨3546735,3833337⟩,
  ⟨3546699,3833305⟩,
  ⟨3546663,3833273⟩,
  ⟨3546627,3833241⟩,
  ⟨3546590,3833208⟩,
  ⟨3546554,3833176⟩,
  ⟨3546518,3833144⟩,
  ⟨3546482,3833112⟩
]

theorem screenA606900Block15232_15264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15232 screenA606900Boundary15264 screenA606900Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15232 screenA606900Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15264_15296 : List CellEndpoint := [
  ⟨3546446,3833080⟩,
  ⟨3546410,3833047⟩,
  ⟨3546374,3833015⟩,
  ⟨3546338,3832983⟩,
  ⟨3546302,3832951⟩,
  ⟨3546266,3832918⟩,
  ⟨3546230,3832886⟩,
  ⟨3546194,3832854⟩,
  ⟨3546158,3832822⟩,
  ⟨3546122,3832790⟩,
  ⟨3546085,3832757⟩,
  ⟨3546049,3832725⟩,
  ⟨3546013,3832693⟩,
  ⟨3545977,3832661⟩,
  ⟨3545941,3832629⟩,
  ⟨3545905,3832596⟩,
  ⟨3545869,3832564⟩,
  ⟨3545833,3832532⟩,
  ⟨3545797,3832500⟩,
  ⟨3545761,3832468⟩,
  ⟨3545725,3832436⟩,
  ⟨3545689,3832403⟩,
  ⟨3545653,3832371⟩,
  ⟨3545617,3832339⟩,
  ⟨3545581,3832307⟩,
  ⟨3545545,3832275⟩,
  ⟨3545509,3832242⟩,
  ⟨3545473,3832210⟩,
  ⟨3545437,3832178⟩,
  ⟨3545401,3832146⟩,
  ⟨3545365,3832114⟩,
  ⟨3545329,3832082⟩
]

theorem screenA606900Block15264_15296 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15264 screenA606900Boundary15296 screenA606900Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15264 screenA606900Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15296_15328 : List CellEndpoint := [
  ⟨3545293,3832050⟩,
  ⟨3545257,3832017⟩,
  ⟨3545221,3831985⟩,
  ⟨3545185,3831953⟩,
  ⟨3545149,3831921⟩,
  ⟨3545113,3831889⟩,
  ⟨3545077,3831857⟩,
  ⟨3545041,3831824⟩,
  ⟨3545005,3831792⟩,
  ⟨3544969,3831760⟩,
  ⟨3544933,3831728⟩,
  ⟨3544897,3831696⟩,
  ⟨3544861,3831664⟩,
  ⟨3544825,3831632⟩,
  ⟨3544789,3831599⟩,
  ⟨3544753,3831567⟩,
  ⟨3544717,3831535⟩,
  ⟨3544681,3831503⟩,
  ⟨3544645,3831471⟩,
  ⟨3544609,3831439⟩,
  ⟨3544573,3831407⟩,
  ⟨3544537,3831375⟩,
  ⟨3544501,3831342⟩,
  ⟨3544465,3831310⟩,
  ⟨3544429,3831278⟩,
  ⟨3544393,3831246⟩,
  ⟨3544357,3831214⟩,
  ⟨3544321,3831182⟩,
  ⟨3544285,3831150⟩,
  ⟨3544249,3831118⟩,
  ⟨3544213,3831086⟩,
  ⟨3544177,3831053⟩
]

theorem screenA606900Block15296_15328 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15296 screenA606900Boundary15328 screenA606900Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15296 screenA606900Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15328_15360 : List CellEndpoint := [
  ⟨3544141,3831021⟩,
  ⟨3544105,3830989⟩,
  ⟨3544069,3830957⟩,
  ⟨3544033,3830925⟩,
  ⟨3543997,3830893⟩,
  ⟨3543961,3830861⟩,
  ⟨3543925,3830829⟩,
  ⟨3543889,3830797⟩,
  ⟨3543853,3830765⟩,
  ⟨3543817,3830733⟩,
  ⟨3543782,3830700⟩,
  ⟨3543746,3830668⟩,
  ⟨3543710,3830636⟩,
  ⟨3543674,3830604⟩,
  ⟨3543638,3830572⟩,
  ⟨3543602,3830540⟩,
  ⟨3543566,3830508⟩,
  ⟨3543530,3830476⟩,
  ⟨3543494,3830444⟩,
  ⟨3543458,3830412⟩,
  ⟨3543422,3830380⟩,
  ⟨3543386,3830348⟩,
  ⟨3543350,3830316⟩,
  ⟨3543315,3830284⟩,
  ⟨3543279,3830251⟩,
  ⟨3543243,3830219⟩,
  ⟨3543207,3830187⟩,
  ⟨3543171,3830155⟩,
  ⟨3543135,3830123⟩,
  ⟨3543099,3830091⟩,
  ⟨3543063,3830059⟩,
  ⟨3543027,3830027⟩
]

theorem screenA606900Block15328_15360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15328 screenA606900Boundary15360 screenA606900Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15328 screenA606900Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14848_14912 : List CellEndpoint := screenA606900Rows14848_14880++screenA606900Rows14880_14912
theorem screenA606900Block14848_14912 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14848 screenA606900Boundary14912 screenA606900Rows14848_14912 :=
  screenA606900Block14848_14880.append screenA606900Block14880_14912

def screenA606900Rows14912_14976 : List CellEndpoint := screenA606900Rows14912_14944++screenA606900Rows14944_14976
theorem screenA606900Block14912_14976 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14912 screenA606900Boundary14976 screenA606900Rows14912_14976 :=
  screenA606900Block14912_14944.append screenA606900Block14944_14976

def screenA606900Rows14848_14976 : List CellEndpoint := screenA606900Rows14848_14912++screenA606900Rows14912_14976
theorem screenA606900Block14848_14976 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14848 screenA606900Boundary14976 screenA606900Rows14848_14976 :=
  screenA606900Block14848_14912.append screenA606900Block14912_14976

def screenA606900Rows14976_15040 : List CellEndpoint := screenA606900Rows14976_15008++screenA606900Rows15008_15040
theorem screenA606900Block14976_15040 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14976 screenA606900Boundary15040 screenA606900Rows14976_15040 :=
  screenA606900Block14976_15008.append screenA606900Block15008_15040

def screenA606900Rows15040_15104 : List CellEndpoint := screenA606900Rows15040_15072++screenA606900Rows15072_15104
theorem screenA606900Block15040_15104 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15040 screenA606900Boundary15104 screenA606900Rows15040_15104 :=
  screenA606900Block15040_15072.append screenA606900Block15072_15104

def screenA606900Rows14976_15104 : List CellEndpoint := screenA606900Rows14976_15040++screenA606900Rows15040_15104
theorem screenA606900Block14976_15104 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14976 screenA606900Boundary15104 screenA606900Rows14976_15104 :=
  screenA606900Block14976_15040.append screenA606900Block15040_15104

def screenA606900Rows14848_15104 : List CellEndpoint := screenA606900Rows14848_14976++screenA606900Rows14976_15104
theorem screenA606900Block14848_15104 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14848 screenA606900Boundary15104 screenA606900Rows14848_15104 :=
  screenA606900Block14848_14976.append screenA606900Block14976_15104

def screenA606900Rows15104_15168 : List CellEndpoint := screenA606900Rows15104_15136++screenA606900Rows15136_15168
theorem screenA606900Block15104_15168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15104 screenA606900Boundary15168 screenA606900Rows15104_15168 :=
  screenA606900Block15104_15136.append screenA606900Block15136_15168

def screenA606900Rows15168_15232 : List CellEndpoint := screenA606900Rows15168_15200++screenA606900Rows15200_15232
theorem screenA606900Block15168_15232 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15168 screenA606900Boundary15232 screenA606900Rows15168_15232 :=
  screenA606900Block15168_15200.append screenA606900Block15200_15232

def screenA606900Rows15104_15232 : List CellEndpoint := screenA606900Rows15104_15168++screenA606900Rows15168_15232
theorem screenA606900Block15104_15232 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15104 screenA606900Boundary15232 screenA606900Rows15104_15232 :=
  screenA606900Block15104_15168.append screenA606900Block15168_15232

def screenA606900Rows15232_15296 : List CellEndpoint := screenA606900Rows15232_15264++screenA606900Rows15264_15296
theorem screenA606900Block15232_15296 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15232 screenA606900Boundary15296 screenA606900Rows15232_15296 :=
  screenA606900Block15232_15264.append screenA606900Block15264_15296

def screenA606900Rows15296_15360 : List CellEndpoint := screenA606900Rows15296_15328++screenA606900Rows15328_15360
theorem screenA606900Block15296_15360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15296 screenA606900Boundary15360 screenA606900Rows15296_15360 :=
  screenA606900Block15296_15328.append screenA606900Block15328_15360

def screenA606900Rows15232_15360 : List CellEndpoint := screenA606900Rows15232_15296++screenA606900Rows15296_15360
theorem screenA606900Block15232_15360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15232 screenA606900Boundary15360 screenA606900Rows15232_15360 :=
  screenA606900Block15232_15296.append screenA606900Block15296_15360

def screenA606900Rows15104_15360 : List CellEndpoint := screenA606900Rows15104_15232++screenA606900Rows15232_15360
theorem screenA606900Block15104_15360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15104 screenA606900Boundary15360 screenA606900Rows15104_15360 :=
  screenA606900Block15104_15232.append screenA606900Block15232_15360

def screenA606900Rows14848_15360 : List CellEndpoint := screenA606900Rows14848_15104++screenA606900Rows15104_15360
theorem screenA606900Block14848_15360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14848 screenA606900Boundary15360 screenA606900Rows14848_15360 :=
  screenA606900Block14848_15104.append screenA606900Block15104_15360

end V8.RealModel.ScreenGrid
