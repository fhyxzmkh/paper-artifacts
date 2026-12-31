import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows03584_03616 : List CellEndpoint := [
  ⟨4000976,4253824⟩,
  ⟨4000844,4253699⟩,
  ⟨4000712,4253574⟩,
  ⟨4000580,4253450⟩,
  ⟨4000449,4253325⟩,
  ⟨4000317,4253200⟩,
  ⟨4000185,4253075⟩,
  ⟨4000053,4252951⟩,
  ⟨3999921,4252826⟩,
  ⟨3999790,4252701⟩,
  ⟨3999658,4252577⟩,
  ⟨3999526,4252452⟩,
  ⟨3999395,4252328⟩,
  ⟨3999263,4252203⟩,
  ⟨3999131,4252079⟩,
  ⟨3999000,4251954⟩,
  ⟨3998868,4251830⟩,
  ⟨3998737,4251705⟩,
  ⟨3998606,4251581⟩,
  ⟨3998474,4251457⟩,
  ⟨3998343,4251333⟩,
  ⟨3998212,4251208⟩,
  ⟨3998080,4251084⟩,
  ⟨3997949,4250960⟩,
  ⟨3997818,4250836⟩,
  ⟨3997687,4250712⟩,
  ⟨3997555,4250588⟩,
  ⟨3997424,4250463⟩,
  ⟨3997293,4250339⟩,
  ⟨3997162,4250215⟩,
  ⟨3997031,4250091⟩,
  ⟨3996900,4249968⟩
]

theorem screenA213700Block03584_03616 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03584 screenA213700Boundary03616 screenA213700Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3584 screenA213700Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03616_03648 : List CellEndpoint := [
  ⟨3996769,4249844⟩,
  ⟨3996638,4249720⟩,
  ⟨3996507,4249596⟩,
  ⟨3996376,4249472⟩,
  ⟨3996246,4249348⟩,
  ⟨3996115,4249225⟩,
  ⟨3995984,4249101⟩,
  ⟨3995853,4248977⟩,
  ⟨3995722,4248853⟩,
  ⟨3995592,4248730⟩,
  ⟨3995461,4248606⟩,
  ⟨3995331,4248483⟩,
  ⟨3995200,4248359⟩,
  ⟨3995069,4248236⟩,
  ⟨3994939,4248112⟩,
  ⟨3994808,4247989⟩,
  ⟨3994678,4247865⟩,
  ⟨3994547,4247742⟩,
  ⟨3994417,4247619⟩,
  ⟨3994287,4247495⟩,
  ⟨3994156,4247372⟩,
  ⟨3994026,4247249⟩,
  ⟨3993896,4247125⟩,
  ⟨3993766,4247002⟩,
  ⟨3993635,4246879⟩,
  ⟨3993505,4246756⟩,
  ⟨3993375,4246633⟩,
  ⟨3993245,4246510⟩,
  ⟨3993115,4246387⟩,
  ⟨3992985,4246264⟩,
  ⟨3992855,4246141⟩,
  ⟨3992725,4246018⟩
]

theorem screenA213700Block03616_03648 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03616 screenA213700Boundary03648 screenA213700Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3616 screenA213700Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03648_03680 : List CellEndpoint := [
  ⟨3992595,4245895⟩,
  ⟨3992465,4245772⟩,
  ⟨3992335,4245649⟩,
  ⟨3992205,4245526⟩,
  ⟨3992076,4245403⟩,
  ⟨3991946,4245281⟩,
  ⟨3991816,4245158⟩,
  ⟨3991686,4245035⟩,
  ⟨3991557,4244912⟩,
  ⟨3991427,4244790⟩,
  ⟨3991297,4244667⟩,
  ⟨3991168,4244545⟩,
  ⟨3991038,4244422⟩,
  ⟨3990909,4244300⟩,
  ⟨3990779,4244177⟩,
  ⟨3990650,4244055⟩,
  ⟨3990520,4243932⟩,
  ⟨3990391,4243810⟩,
  ⟨3990261,4243687⟩,
  ⟨3990132,4243565⟩,
  ⟨3990003,4243443⟩,
  ⟨3989873,4243320⟩,
  ⟨3989744,4243198⟩,
  ⟨3989615,4243076⟩,
  ⟨3989486,4242954⟩,
  ⟨3989357,4242832⟩,
  ⟨3989228,4242709⟩,
  ⟨3989098,4242587⟩,
  ⟨3988969,4242465⟩,
  ⟨3988840,4242343⟩,
  ⟨3988711,4242221⟩,
  ⟨3988582,4242099⟩
]

theorem screenA213700Block03648_03680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03648 screenA213700Boundary03680 screenA213700Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3648 screenA213700Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03680_03712 : List CellEndpoint := [
  ⟨3988453,4241977⟩,
  ⟨3988325,4241855⟩,
  ⟨3988196,4241733⟩,
  ⟨3988067,4241611⟩,
  ⟨3987938,4241490⟩,
  ⟨3987809,4241368⟩,
  ⟨3987681,4241246⟩,
  ⟨3987552,4241124⟩,
  ⟨3987423,4241003⟩,
  ⟨3987294,4240881⟩,
  ⟨3987166,4240759⟩,
  ⟨3987037,4240638⟩,
  ⟨3986909,4240516⟩,
  ⟨3986780,4240394⟩,
  ⟨3986652,4240273⟩,
  ⟨3986523,4240151⟩,
  ⟨3986395,4240030⟩,
  ⟨3986266,4239908⟩,
  ⟨3986138,4239787⟩,
  ⟨3986010,4239666⟩,
  ⟨3985881,4239544⟩,
  ⟨3985753,4239423⟩,
  ⟨3985625,4239302⟩,
  ⟨3985497,4239180⟩,
  ⟨3985368,4239059⟩,
  ⟨3985240,4238938⟩,
  ⟨3985112,4238817⟩,
  ⟨3984984,4238696⟩,
  ⟨3984856,4238574⟩,
  ⟨3984728,4238453⟩,
  ⟨3984600,4238332⟩,
  ⟨3984472,4238211⟩
]

theorem screenA213700Block03680_03712 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03680 screenA213700Boundary03712 screenA213700Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3680 screenA213700Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03712_03744 : List CellEndpoint := [
  ⟨3984344,4238090⟩,
  ⟨3984216,4237969⟩,
  ⟨3984088,4237848⟩,
  ⟨3983960,4237727⟩,
  ⟨3983832,4237606⟩,
  ⟨3983705,4237486⟩,
  ⟨3983577,4237365⟩,
  ⟨3983449,4237244⟩,
  ⟨3983321,4237123⟩,
  ⟨3983194,4237002⟩,
  ⟨3983066,4236882⟩,
  ⟨3982939,4236761⟩,
  ⟨3982811,4236640⟩,
  ⟨3982683,4236520⟩,
  ⟨3982556,4236399⟩,
  ⟨3982428,4236279⟩,
  ⟨3982301,4236158⟩,
  ⟨3982174,4236038⟩,
  ⟨3982046,4235917⟩,
  ⟨3981919,4235797⟩,
  ⟨3981791,4235676⟩,
  ⟨3981664,4235556⟩,
  ⟨3981537,4235435⟩,
  ⟨3981410,4235315⟩,
  ⟨3981282,4235195⟩,
  ⟨3981155,4235075⟩,
  ⟨3981028,4234954⟩,
  ⟨3980901,4234834⟩,
  ⟨3980774,4234714⟩,
  ⟨3980647,4234594⟩,
  ⟨3980520,4234474⟩,
  ⟨3980393,4234353⟩
]

theorem screenA213700Block03712_03744 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03712 screenA213700Boundary03744 screenA213700Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3712 screenA213700Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03744_03776 : List CellEndpoint := [
  ⟨3980266,4234233⟩,
  ⟨3980139,4234113⟩,
  ⟨3980012,4233993⟩,
  ⟨3979885,4233873⟩,
  ⟨3979758,4233753⟩,
  ⟨3979632,4233633⟩,
  ⟨3979505,4233514⟩,
  ⟨3979378,4233394⟩,
  ⟨3979251,4233274⟩,
  ⟨3979125,4233154⟩,
  ⟨3978998,4233034⟩,
  ⟨3978871,4232915⟩,
  ⟨3978745,4232795⟩,
  ⟨3978618,4232675⟩,
  ⟨3978492,4232555⟩,
  ⟨3978365,4232436⟩,
  ⟨3978239,4232316⟩,
  ⟨3978112,4232197⟩,
  ⟨3977986,4232077⟩,
  ⟨3977859,4231958⟩,
  ⟨3977733,4231838⟩,
  ⟨3977607,4231719⟩,
  ⟨3977480,4231599⟩,
  ⟨3977354,4231480⟩,
  ⟨3977228,4231360⟩,
  ⟨3977101,4231241⟩,
  ⟨3976975,4231122⟩,
  ⟨3976849,4231002⟩,
  ⟨3976723,4230883⟩,
  ⟨3976597,4230764⟩,
  ⟨3976471,4230645⟩,
  ⟨3976345,4230525⟩
]

theorem screenA213700Block03744_03776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03744 screenA213700Boundary03776 screenA213700Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3744 screenA213700Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03776_03808 : List CellEndpoint := [
  ⟨3976219,4230406⟩,
  ⟨3976093,4230287⟩,
  ⟨3975967,4230168⟩,
  ⟨3975841,4230049⟩,
  ⟨3975715,4229930⟩,
  ⟨3975589,4229811⟩,
  ⟨3975463,4229692⟩,
  ⟨3975338,4229573⟩,
  ⟨3975212,4229454⟩,
  ⟨3975086,4229335⟩,
  ⟨3974960,4229216⟩,
  ⟨3974835,4229097⟩,
  ⟨3974709,4228979⟩,
  ⟨3974583,4228860⟩,
  ⟨3974458,4228741⟩,
  ⟨3974332,4228622⟩,
  ⟨3974207,4228504⟩,
  ⟨3974081,4228385⟩,
  ⟨3973956,4228266⟩,
  ⟨3973830,4228148⟩,
  ⟨3973705,4228029⟩,
  ⟨3973579,4227911⟩,
  ⟨3973454,4227792⟩,
  ⟨3973329,4227674⟩,
  ⟨3973204,4227555⟩,
  ⟨3973078,4227437⟩,
  ⟨3972953,4227318⟩,
  ⟨3972828,4227200⟩,
  ⟨3972703,4227081⟩,
  ⟨3972577,4226963⟩,
  ⟨3972452,4226845⟩,
  ⟨3972327,4226727⟩
]

theorem screenA213700Block03776_03808 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03776 screenA213700Boundary03808 screenA213700Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3776 screenA213700Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03808_03840 : List CellEndpoint := [
  ⟨3972202,4226608⟩,
  ⟨3972077,4226490⟩,
  ⟨3971952,4226372⟩,
  ⟨3971827,4226254⟩,
  ⟨3971702,4226136⟩,
  ⟨3971577,4226017⟩,
  ⟨3971452,4225899⟩,
  ⟨3971328,4225781⟩,
  ⟨3971203,4225663⟩,
  ⟨3971078,4225545⟩,
  ⟨3970953,4225427⟩,
  ⟨3970828,4225309⟩,
  ⟨3970704,4225192⟩,
  ⟨3970579,4225074⟩,
  ⟨3970454,4224956⟩,
  ⟨3970330,4224838⟩,
  ⟨3970205,4224720⟩,
  ⟨3970081,4224602⟩,
  ⟨3969956,4224485⟩,
  ⟨3969832,4224367⟩,
  ⟨3969707,4224249⟩,
  ⟨3969583,4224132⟩,
  ⟨3969458,4224014⟩,
  ⟨3969334,4223896⟩,
  ⟨3969209,4223779⟩,
  ⟨3969085,4223661⟩,
  ⟨3968961,4223544⟩,
  ⟨3968837,4223426⟩,
  ⟨3968712,4223309⟩,
  ⟨3968588,4223191⟩,
  ⟨3968464,4223074⟩,
  ⟨3968340,4222956⟩
]

theorem screenA213700Block03808_03840 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03808 screenA213700Boundary03840 screenA213700Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3808 screenA213700Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03840_03872 : List CellEndpoint := [
  ⟨3968216,4222839⟩,
  ⟨3968091,4222722⟩,
  ⟨3967967,4222604⟩,
  ⟨3967843,4222487⟩,
  ⟨3967719,4222370⟩,
  ⟨3967595,4222253⟩,
  ⟨3967471,4222136⟩,
  ⟨3967347,4222018⟩,
  ⟨3967224,4221901⟩,
  ⟨3967100,4221784⟩,
  ⟨3966976,4221667⟩,
  ⟨3966852,4221550⟩,
  ⟨3966728,4221433⟩,
  ⟨3966604,4221316⟩,
  ⟨3966481,4221199⟩,
  ⟨3966357,4221082⟩,
  ⟨3966233,4220965⟩,
  ⟨3966110,4220848⟩,
  ⟨3965986,4220731⟩,
  ⟨3965862,4220614⟩,
  ⟨3965739,4220498⟩,
  ⟨3965615,4220381⟩,
  ⟨3965492,4220264⟩,
  ⟨3965368,4220147⟩,
  ⟨3965245,4220031⟩,
  ⟨3965122,4219914⟩,
  ⟨3964998,4219797⟩,
  ⟨3964875,4219681⟩,
  ⟨3964751,4219564⟩,
  ⟨3964628,4219448⟩,
  ⟨3964505,4219331⟩,
  ⟨3964382,4219215⟩
]

theorem screenA213700Block03840_03872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03840 screenA213700Boundary03872 screenA213700Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3840 screenA213700Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03872_03904 : List CellEndpoint := [
  ⟨3964258,4219098⟩,
  ⟨3964135,4218982⟩,
  ⟨3964012,4218865⟩,
  ⟨3963889,4218749⟩,
  ⟨3963766,4218632⟩,
  ⟨3963643,4218516⟩,
  ⟨3963520,4218400⟩,
  ⟨3963397,4218283⟩,
  ⟨3963274,4218167⟩,
  ⟨3963151,4218051⟩,
  ⟨3963028,4217935⟩,
  ⟨3962905,4217819⟩,
  ⟨3962782,4217702⟩,
  ⟨3962659,4217586⟩,
  ⟨3962536,4217470⟩,
  ⟨3962414,4217354⟩,
  ⟨3962291,4217238⟩,
  ⟨3962168,4217122⟩,
  ⟨3962045,4217006⟩,
  ⟨3961923,4216890⟩,
  ⟨3961800,4216774⟩,
  ⟨3961677,4216658⟩,
  ⟨3961555,4216542⟩,
  ⟨3961432,4216426⟩,
  ⟨3961310,4216311⟩,
  ⟨3961187,4216195⟩,
  ⟨3961065,4216079⟩,
  ⟨3960942,4215963⟩,
  ⟨3960820,4215848⟩,
  ⟨3960697,4215732⟩,
  ⟨3960575,4215616⟩,
  ⟨3960453,4215501⟩
]

theorem screenA213700Block03872_03904 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03872 screenA213700Boundary03904 screenA213700Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3872 screenA213700Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03904_03936 : List CellEndpoint := [
  ⟨3960330,4215385⟩,
  ⟨3960208,4215269⟩,
  ⟨3960086,4215154⟩,
  ⟨3959963,4215038⟩,
  ⟨3959841,4214923⟩,
  ⟨3959719,4214807⟩,
  ⟨3959597,4214692⟩,
  ⟨3959475,4214576⟩,
  ⟨3959353,4214461⟩,
  ⟨3959231,4214346⟩,
  ⟨3959109,4214230⟩,
  ⟨3958987,4214115⟩,
  ⟨3958865,4214000⟩,
  ⟨3958743,4213884⟩,
  ⟨3958621,4213769⟩,
  ⟨3958499,4213654⟩,
  ⟨3958377,4213539⟩,
  ⟨3958255,4213423⟩,
  ⟨3958133,4213308⟩,
  ⟨3958012,4213193⟩,
  ⟨3957890,4213078⟩,
  ⟨3957768,4212963⟩,
  ⟨3957646,4212848⟩,
  ⟨3957525,4212733⟩,
  ⟨3957403,4212618⟩,
  ⟨3957281,4212503⟩,
  ⟨3957160,4212388⟩,
  ⟨3957038,4212273⟩,
  ⟨3956917,4212158⟩,
  ⟨3956795,4212043⟩,
  ⟨3956674,4211929⟩,
  ⟨3956552,4211814⟩
]

theorem screenA213700Block03904_03936 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03904 screenA213700Boundary03936 screenA213700Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3904 screenA213700Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03936_03968 : List CellEndpoint := [
  ⟨3956431,4211699⟩,
  ⟨3956309,4211584⟩,
  ⟨3956188,4211470⟩,
  ⟨3956067,4211355⟩,
  ⟨3955945,4211240⟩,
  ⟨3955824,4211126⟩,
  ⟨3955703,4211011⟩,
  ⟨3955581,4210896⟩,
  ⟨3955460,4210782⟩,
  ⟨3955339,4210667⟩,
  ⟨3955218,4210553⟩,
  ⟨3955097,4210438⟩,
  ⟨3954976,4210324⟩,
  ⟨3954855,4210209⟩,
  ⟨3954734,4210095⟩,
  ⟨3954613,4209981⟩,
  ⟨3954492,4209866⟩,
  ⟨3954371,4209752⟩,
  ⟨3954250,4209638⟩,
  ⟨3954129,4209523⟩,
  ⟨3954008,4209409⟩,
  ⟨3953887,4209295⟩,
  ⟨3953766,4209181⟩,
  ⟨3953645,4209067⟩,
  ⟨3953525,4208952⟩,
  ⟨3953404,4208838⟩,
  ⟨3953283,4208724⟩,
  ⟨3953162,4208610⟩,
  ⟨3953042,4208496⟩,
  ⟨3952921,4208382⟩,
  ⟨3952800,4208268⟩,
  ⟨3952680,4208154⟩
]

theorem screenA213700Block03936_03968 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03936 screenA213700Boundary03968 screenA213700Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3936 screenA213700Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03968_04000 : List CellEndpoint := [
  ⟨3952559,4208040⟩,
  ⟨3952439,4207926⟩,
  ⟨3952318,4207812⟩,
  ⟨3952198,4207699⟩,
  ⟨3952077,4207585⟩,
  ⟨3951957,4207471⟩,
  ⟨3951837,4207357⟩,
  ⟨3951716,4207243⟩,
  ⟨3951596,4207130⟩,
  ⟨3951476,4207016⟩,
  ⟨3951355,4206902⟩,
  ⟨3951235,4206789⟩,
  ⟨3951115,4206675⟩,
  ⟨3950995,4206561⟩,
  ⟨3950874,4206448⟩,
  ⟨3950754,4206334⟩,
  ⟨3950634,4206221⟩,
  ⟨3950514,4206107⟩,
  ⟨3950394,4205994⟩,
  ⟨3950274,4205880⟩,
  ⟨3950154,4205767⟩,
  ⟨3950034,4205653⟩,
  ⟨3949914,4205540⟩,
  ⟨3949794,4205427⟩,
  ⟨3949674,4205313⟩,
  ⟨3949554,4205200⟩,
  ⟨3949434,4205087⟩,
  ⟨3949314,4204974⟩,
  ⟨3949195,4204860⟩,
  ⟨3949075,4204747⟩,
  ⟨3948955,4204634⟩,
  ⟨3948835,4204521⟩
]

theorem screenA213700Block03968_04000 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03968 screenA213700Boundary04000 screenA213700Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3968 screenA213700Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04000_04032 : List CellEndpoint := [
  ⟨3948716,4204408⟩,
  ⟨3948596,4204295⟩,
  ⟨3948476,4204182⟩,
  ⟨3948357,4204069⟩,
  ⟨3948237,4203956⟩,
  ⟨3948117,4203843⟩,
  ⟨3947998,4203730⟩,
  ⟨3947878,4203617⟩,
  ⟨3947759,4203504⟩,
  ⟨3947639,4203391⟩,
  ⟨3947520,4203278⟩,
  ⟨3947401,4203165⟩,
  ⟨3947281,4203052⟩,
  ⟨3947162,4202940⟩,
  ⟨3947043,4202827⟩,
  ⟨3946923,4202714⟩,
  ⟨3946804,4202601⟩,
  ⟨3946685,4202489⟩,
  ⟨3946566,4202376⟩,
  ⟨3946446,4202264⟩,
  ⟨3946327,4202151⟩,
  ⟨3946208,4202038⟩,
  ⟨3946089,4201926⟩,
  ⟨3945970,4201813⟩,
  ⟨3945851,4201701⟩,
  ⟨3945732,4201588⟩,
  ⟨3945613,4201476⟩,
  ⟨3945494,4201363⟩,
  ⟨3945375,4201251⟩,
  ⟨3945256,4201139⟩,
  ⟨3945137,4201026⟩,
  ⟨3945018,4200914⟩
]

theorem screenA213700Block04000_04032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04000 screenA213700Boundary04032 screenA213700Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4000 screenA213700Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04032_04064 : List CellEndpoint := [
  ⟨3944899,4200802⟩,
  ⟨3944780,4200689⟩,
  ⟨3944662,4200577⟩,
  ⟨3944543,4200465⟩,
  ⟨3944424,4200353⟩,
  ⟨3944305,4200240⟩,
  ⟨3944187,4200128⟩,
  ⟨3944068,4200016⟩,
  ⟨3943949,4199904⟩,
  ⟨3943831,4199792⟩,
  ⟨3943712,4199680⟩,
  ⟨3943593,4199568⟩,
  ⟨3943475,4199456⟩,
  ⟨3943356,4199344⟩,
  ⟨3943238,4199232⟩,
  ⟨3943119,4199120⟩,
  ⟨3943001,4199008⟩,
  ⟨3942883,4198896⟩,
  ⟨3942764,4198784⟩,
  ⟨3942646,4198673⟩,
  ⟨3942528,4198561⟩,
  ⟨3942409,4198449⟩,
  ⟨3942291,4198337⟩,
  ⟨3942173,4198226⟩,
  ⟨3942054,4198114⟩,
  ⟨3941936,4198002⟩,
  ⟨3941818,4197890⟩,
  ⟨3941700,4197779⟩,
  ⟨3941582,4197667⟩,
  ⟨3941464,4197556⟩,
  ⟨3941346,4197444⟩,
  ⟨3941228,4197333⟩
]

theorem screenA213700Block04032_04064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04032 screenA213700Boundary04064 screenA213700Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4032 screenA213700Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows04064_04096 : List CellEndpoint := [
  ⟨3941110,4197221⟩,
  ⟨3940992,4197110⟩,
  ⟨3940874,4196998⟩,
  ⟨3940756,4196887⟩,
  ⟨3940638,4196775⟩,
  ⟨3940520,4196664⟩,
  ⟨3940402,4196553⟩,
  ⟨3940284,4196441⟩,
  ⟨3940166,4196330⟩,
  ⟨3940049,4196219⟩,
  ⟨3939931,4196107⟩,
  ⟨3939813,4195996⟩,
  ⟨3939695,4195885⟩,
  ⟨3939578,4195774⟩,
  ⟨3939460,4195663⟩,
  ⟨3939342,4195551⟩,
  ⟨3939225,4195440⟩,
  ⟨3939107,4195329⟩,
  ⟨3938990,4195218⟩,
  ⟨3938872,4195107⟩,
  ⟨3938755,4194996⟩,
  ⟨3938637,4194885⟩,
  ⟨3938520,4194774⟩,
  ⟨3938402,4194663⟩,
  ⟨3938285,4194552⟩,
  ⟨3938167,4194441⟩,
  ⟨3938050,4194331⟩,
  ⟨3937933,4194220⟩,
  ⟨3937815,4194109⟩,
  ⟨3937698,4193998⟩,
  ⟨3937581,4193887⟩,
  ⟨3937464,4193777⟩
]

theorem screenA213700Block04064_04096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04064 screenA213700Boundary04096 screenA213700Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 4064 screenA213700Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03584_03648 : List CellEndpoint := screenA213700Rows03584_03616++screenA213700Rows03616_03648
theorem screenA213700Block03584_03648 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03584 screenA213700Boundary03648 screenA213700Rows03584_03648 :=
  screenA213700Block03584_03616.append screenA213700Block03616_03648

def screenA213700Rows03648_03712 : List CellEndpoint := screenA213700Rows03648_03680++screenA213700Rows03680_03712
theorem screenA213700Block03648_03712 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03648 screenA213700Boundary03712 screenA213700Rows03648_03712 :=
  screenA213700Block03648_03680.append screenA213700Block03680_03712

def screenA213700Rows03584_03712 : List CellEndpoint := screenA213700Rows03584_03648++screenA213700Rows03648_03712
theorem screenA213700Block03584_03712 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03584 screenA213700Boundary03712 screenA213700Rows03584_03712 :=
  screenA213700Block03584_03648.append screenA213700Block03648_03712

def screenA213700Rows03712_03776 : List CellEndpoint := screenA213700Rows03712_03744++screenA213700Rows03744_03776
theorem screenA213700Block03712_03776 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03712 screenA213700Boundary03776 screenA213700Rows03712_03776 :=
  screenA213700Block03712_03744.append screenA213700Block03744_03776

def screenA213700Rows03776_03840 : List CellEndpoint := screenA213700Rows03776_03808++screenA213700Rows03808_03840
theorem screenA213700Block03776_03840 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03776 screenA213700Boundary03840 screenA213700Rows03776_03840 :=
  screenA213700Block03776_03808.append screenA213700Block03808_03840

def screenA213700Rows03712_03840 : List CellEndpoint := screenA213700Rows03712_03776++screenA213700Rows03776_03840
theorem screenA213700Block03712_03840 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03712 screenA213700Boundary03840 screenA213700Rows03712_03840 :=
  screenA213700Block03712_03776.append screenA213700Block03776_03840

def screenA213700Rows03584_03840 : List CellEndpoint := screenA213700Rows03584_03712++screenA213700Rows03712_03840
theorem screenA213700Block03584_03840 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03584 screenA213700Boundary03840 screenA213700Rows03584_03840 :=
  screenA213700Block03584_03712.append screenA213700Block03712_03840

def screenA213700Rows03840_03904 : List CellEndpoint := screenA213700Rows03840_03872++screenA213700Rows03872_03904
theorem screenA213700Block03840_03904 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03840 screenA213700Boundary03904 screenA213700Rows03840_03904 :=
  screenA213700Block03840_03872.append screenA213700Block03872_03904

def screenA213700Rows03904_03968 : List CellEndpoint := screenA213700Rows03904_03936++screenA213700Rows03936_03968
theorem screenA213700Block03904_03968 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03904 screenA213700Boundary03968 screenA213700Rows03904_03968 :=
  screenA213700Block03904_03936.append screenA213700Block03936_03968

def screenA213700Rows03840_03968 : List CellEndpoint := screenA213700Rows03840_03904++screenA213700Rows03904_03968
theorem screenA213700Block03840_03968 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03840 screenA213700Boundary03968 screenA213700Rows03840_03968 :=
  screenA213700Block03840_03904.append screenA213700Block03904_03968

def screenA213700Rows03968_04032 : List CellEndpoint := screenA213700Rows03968_04000++screenA213700Rows04000_04032
theorem screenA213700Block03968_04032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03968 screenA213700Boundary04032 screenA213700Rows03968_04032 :=
  screenA213700Block03968_04000.append screenA213700Block04000_04032

def screenA213700Rows04032_04096 : List CellEndpoint := screenA213700Rows04032_04064++screenA213700Rows04064_04096
theorem screenA213700Block04032_04096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04032 screenA213700Boundary04096 screenA213700Rows04032_04096 :=
  screenA213700Block04032_04064.append screenA213700Block04064_04096

def screenA213700Rows03968_04096 : List CellEndpoint := screenA213700Rows03968_04032++screenA213700Rows04032_04096
theorem screenA213700Block03968_04096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03968 screenA213700Boundary04096 screenA213700Rows03968_04096 :=
  screenA213700Block03968_04032.append screenA213700Block04032_04096

def screenA213700Rows03840_04096 : List CellEndpoint := screenA213700Rows03840_03968++screenA213700Rows03968_04096
theorem screenA213700Block03840_04096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03840 screenA213700Boundary04096 screenA213700Rows03840_04096 :=
  screenA213700Block03840_03968.append screenA213700Block03968_04096

def screenA213700Rows03584_04096 : List CellEndpoint := screenA213700Rows03584_03840++screenA213700Rows03840_04096
theorem screenA213700Block03584_04096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03584 screenA213700Boundary04096 screenA213700Rows03584_04096 :=
  screenA213700Block03584_03840.append screenA213700Block03840_04096

end V8.RealModel.ScreenGrid
