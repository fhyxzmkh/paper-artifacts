import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows03584_03616 : List CellEndpoint := [
  ⟨3983075,4236894⟩,
  ⟨3982942,4236769⟩,
  ⟨3982810,4236644⟩,
  ⟨3982677,4236518⟩,
  ⟨3982545,4236393⟩,
  ⟨3982412,4236268⟩,
  ⟨3982280,4236143⟩,
  ⟨3982148,4236018⟩,
  ⟨3982015,4235893⟩,
  ⟨3981883,4235767⟩,
  ⟨3981751,4235642⟩,
  ⟨3981619,4235517⟩,
  ⟨3981486,4235392⟩,
  ⟨3981354,4235267⟩,
  ⟨3981222,4235143⟩,
  ⟨3981090,4235018⟩,
  ⟨3980958,4234893⟩,
  ⟨3980826,4234768⟩,
  ⟨3980694,4234643⟩,
  ⟨3980562,4234518⟩,
  ⟨3980430,4234394⟩,
  ⟨3980299,4234269⟩,
  ⟨3980167,4234144⟩,
  ⟨3980035,4234020⟩,
  ⟨3979903,4233895⟩,
  ⟨3979771,4233770⟩,
  ⟨3979640,4233646⟩,
  ⟨3979508,4233521⟩,
  ⟨3979376,4233397⟩,
  ⟨3979245,4233272⟩,
  ⟨3979113,4233148⟩,
  ⟨3978982,4233024⟩
]

theorem screenA198400Block03584_03616 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03584 screenA198400Boundary03616 screenA198400Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3584 screenA198400Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03616_03648 : List CellEndpoint := [
  ⟨3978850,4232899⟩,
  ⟨3978719,4232775⟩,
  ⟨3978587,4232651⟩,
  ⟨3978456,4232526⟩,
  ⟨3978325,4232402⟩,
  ⟨3978193,4232278⟩,
  ⟨3978062,4232154⟩,
  ⟨3977931,4232030⟩,
  ⟨3977799,4231906⟩,
  ⟨3977668,4231781⟩,
  ⟨3977537,4231657⟩,
  ⟨3977406,4231533⟩,
  ⟨3977275,4231409⟩,
  ⟨3977144,4231285⟩,
  ⟨3977013,4231161⟩,
  ⟨3976882,4231038⟩,
  ⟨3976751,4230914⟩,
  ⟨3976620,4230790⟩,
  ⟨3976489,4230666⟩,
  ⟨3976358,4230542⟩,
  ⟨3976227,4230419⟩,
  ⟨3976096,4230295⟩,
  ⟨3975965,4230171⟩,
  ⟨3975835,4230048⟩,
  ⟨3975704,4229924⟩,
  ⟨3975573,4229800⟩,
  ⟨3975442,4229677⟩,
  ⟨3975312,4229553⟩,
  ⟨3975181,4229430⟩,
  ⟨3975051,4229306⟩,
  ⟨3974920,4229183⟩,
  ⟨3974790,4229059⟩
]

theorem screenA198400Block03616_03648 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03616 screenA198400Boundary03648 screenA198400Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3616 screenA198400Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03648_03680 : List CellEndpoint := [
  ⟨3974659,4228936⟩,
  ⟨3974529,4228813⟩,
  ⟨3974398,4228689⟩,
  ⟨3974268,4228566⟩,
  ⟨3974138,4228443⟩,
  ⟨3974007,4228320⟩,
  ⟨3973877,4228196⟩,
  ⟨3973747,4228073⟩,
  ⟨3973616,4227950⟩,
  ⟨3973486,4227827⟩,
  ⟨3973356,4227704⟩,
  ⟨3973226,4227581⟩,
  ⟨3973096,4227458⟩,
  ⟨3972966,4227335⟩,
  ⟨3972836,4227212⟩,
  ⟨3972706,4227089⟩,
  ⟨3972576,4226966⟩,
  ⟨3972446,4226843⟩,
  ⟨3972316,4226721⟩,
  ⟨3972186,4226598⟩,
  ⟨3972056,4226475⟩,
  ⟨3971927,4226352⟩,
  ⟨3971797,4226230⟩,
  ⟨3971667,4226107⟩,
  ⟨3971537,4225984⟩,
  ⟨3971408,4225862⟩,
  ⟨3971278,4225739⟩,
  ⟨3971148,4225616⟩,
  ⟨3971019,4225494⟩,
  ⟨3970889,4225371⟩,
  ⟨3970760,4225249⟩,
  ⟨3970630,4225127⟩
]

theorem screenA198400Block03648_03680 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03648 screenA198400Boundary03680 screenA198400Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3648 screenA198400Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03680_03712 : List CellEndpoint := [
  ⟨3970501,4225004⟩,
  ⟨3970371,4224882⟩,
  ⟨3970242,4224759⟩,
  ⟨3970112,4224637⟩,
  ⟨3969983,4224515⟩,
  ⟨3969854,4224393⟩,
  ⟨3969725,4224270⟩,
  ⟨3969595,4224148⟩,
  ⟨3969466,4224026⟩,
  ⟨3969337,4223904⟩,
  ⟨3969208,4223782⟩,
  ⟨3969079,4223660⟩,
  ⟨3968950,4223538⟩,
  ⟨3968821,4223416⟩,
  ⟨3968692,4223294⟩,
  ⟨3968563,4223172⟩,
  ⟨3968434,4223050⟩,
  ⟨3968305,4222928⟩,
  ⟨3968176,4222806⟩,
  ⟨3968047,4222684⟩,
  ⟨3967918,4222562⟩,
  ⟨3967789,4222441⟩,
  ⟨3967660,4222319⟩,
  ⟨3967532,4222197⟩,
  ⟨3967403,4222075⟩,
  ⟨3967274,4221954⟩,
  ⟨3967146,4221832⟩,
  ⟨3967017,4221710⟩,
  ⟨3966888,4221589⟩,
  ⟨3966760,4221467⟩,
  ⟨3966631,4221346⟩,
  ⟨3966503,4221224⟩
]

theorem screenA198400Block03680_03712 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03680 screenA198400Boundary03712 screenA198400Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3680 screenA198400Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03712_03744 : List CellEndpoint := [
  ⟨3966374,4221103⟩,
  ⟨3966246,4220981⟩,
  ⟨3966118,4220860⟩,
  ⟨3965989,4220739⟩,
  ⟨3965861,4220617⟩,
  ⟨3965732,4220496⟩,
  ⟨3965604,4220375⟩,
  ⟨3965476,4220254⟩,
  ⟨3965348,4220132⟩,
  ⟨3965220,4220011⟩,
  ⟨3965091,4219890⟩,
  ⟨3964963,4219769⟩,
  ⟨3964835,4219648⟩,
  ⟨3964707,4219527⟩,
  ⟨3964579,4219406⟩,
  ⟨3964451,4219285⟩,
  ⟨3964323,4219164⟩,
  ⟨3964195,4219043⟩,
  ⟨3964067,4218922⟩,
  ⟨3963939,4218801⟩,
  ⟨3963811,4218680⟩,
  ⟨3963684,4218559⟩,
  ⟨3963556,4218438⟩,
  ⟨3963428,4218318⟩,
  ⟨3963300,4218197⟩,
  ⟨3963173,4218076⟩,
  ⟨3963045,4217955⟩,
  ⟨3962917,4217835⟩,
  ⟨3962790,4217714⟩,
  ⟨3962662,4217594⟩,
  ⟨3962535,4217473⟩,
  ⟨3962407,4217352⟩
]

theorem screenA198400Block03712_03744 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03712 screenA198400Boundary03744 screenA198400Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3712 screenA198400Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03744_03776 : List CellEndpoint := [
  ⟨3962280,4217232⟩,
  ⟨3962152,4217111⟩,
  ⟨3962025,4216991⟩,
  ⟨3961897,4216871⟩,
  ⟨3961770,4216750⟩,
  ⟨3961643,4216630⟩,
  ⟨3961515,4216509⟩,
  ⟨3961388,4216389⟩,
  ⟨3961261,4216269⟩,
  ⟨3961134,4216149⟩,
  ⟨3961006,4216028⟩,
  ⟨3960879,4215908⟩,
  ⟨3960752,4215788⟩,
  ⟨3960625,4215668⟩,
  ⟨3960498,4215548⟩,
  ⟨3960371,4215428⟩,
  ⟨3960244,4215308⟩,
  ⟨3960117,4215188⟩,
  ⟨3959990,4215068⟩,
  ⟨3959863,4214948⟩,
  ⟨3959736,4214828⟩,
  ⟨3959609,4214708⟩,
  ⟨3959482,4214588⟩,
  ⟨3959356,4214468⟩,
  ⟨3959229,4214348⟩,
  ⟨3959102,4214229⟩,
  ⟨3958975,4214109⟩,
  ⟨3958849,4213989⟩,
  ⟨3958722,4213869⟩,
  ⟨3958596,4213750⟩,
  ⟨3958469,4213630⟩,
  ⟨3958342,4213510⟩
]

theorem screenA198400Block03744_03776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03744 screenA198400Boundary03776 screenA198400Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3744 screenA198400Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03776_03808 : List CellEndpoint := [
  ⟨3958216,4213391⟩,
  ⟨3958089,4213271⟩,
  ⟨3957963,4213152⟩,
  ⟨3957836,4213032⟩,
  ⟨3957710,4212913⟩,
  ⟨3957584,4212793⟩,
  ⟨3957457,4212674⟩,
  ⟨3957331,4212554⟩,
  ⟨3957205,4212435⟩,
  ⟨3957078,4212316⟩,
  ⟨3956952,4212196⟩,
  ⟨3956826,4212077⟩,
  ⟨3956700,4211958⟩,
  ⟨3956574,4211839⟩,
  ⟨3956448,4211719⟩,
  ⟨3956322,4211600⟩,
  ⟨3956196,4211481⟩,
  ⟨3956070,4211362⟩,
  ⟨3955944,4211243⟩,
  ⟨3955818,4211124⟩,
  ⟨3955692,4211005⟩,
  ⟨3955566,4210886⟩,
  ⟨3955440,4210767⟩,
  ⟨3955314,4210648⟩,
  ⟨3955188,4210529⟩,
  ⟨3955062,4210410⟩,
  ⟨3954937,4210291⟩,
  ⟨3954811,4210173⟩,
  ⟨3954685,4210054⟩,
  ⟨3954560,4209935⟩,
  ⟨3954434,4209816⟩,
  ⟨3954308,4209698⟩
]

theorem screenA198400Block03776_03808 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03776 screenA198400Boundary03808 screenA198400Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3776 screenA198400Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03808_03840 : List CellEndpoint := [
  ⟨3954183,4209579⟩,
  ⟨3954057,4209460⟩,
  ⟨3953932,4209342⟩,
  ⟨3953806,4209223⟩,
  ⟨3953681,4209104⟩,
  ⟨3953555,4208986⟩,
  ⟨3953430,4208867⟩,
  ⟨3953305,4208749⟩,
  ⟨3953179,4208630⟩,
  ⟨3953054,4208512⟩,
  ⟨3952929,4208394⟩,
  ⟨3952803,4208275⟩,
  ⟨3952678,4208157⟩,
  ⟨3952553,4208038⟩,
  ⟨3952428,4207920⟩,
  ⟨3952303,4207802⟩,
  ⟨3952177,4207684⟩,
  ⟨3952052,4207565⟩,
  ⟨3951927,4207447⟩,
  ⟨3951802,4207329⟩,
  ⟨3951677,4207211⟩,
  ⟨3951552,4207093⟩,
  ⟨3951427,4206975⟩,
  ⟨3951303,4206857⟩,
  ⟨3951178,4206739⟩,
  ⟨3951053,4206621⟩,
  ⟨3950928,4206503⟩,
  ⟨3950803,4206385⟩,
  ⟨3950678,4206267⟩,
  ⟨3950554,4206149⟩,
  ⟨3950429,4206031⟩,
  ⟨3950304,4205913⟩
]

theorem screenA198400Block03808_03840 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03808 screenA198400Boundary03840 screenA198400Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3808 screenA198400Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03840_03872 : List CellEndpoint := [
  ⟨3950180,4205796⟩,
  ⟨3950055,4205678⟩,
  ⟨3949930,4205560⟩,
  ⟨3949806,4205442⟩,
  ⟨3949681,4205325⟩,
  ⟨3949557,4205207⟩,
  ⟨3949432,4205090⟩,
  ⟨3949308,4204972⟩,
  ⟨3949184,4204854⟩,
  ⟨3949059,4204737⟩,
  ⟨3948935,4204619⟩,
  ⟨3948810,4204502⟩,
  ⟨3948686,4204384⟩,
  ⟨3948562,4204267⟩,
  ⟨3948438,4204150⟩,
  ⟨3948313,4204032⟩,
  ⟨3948189,4203915⟩,
  ⟨3948065,4203797⟩,
  ⟨3947941,4203680⟩,
  ⟨3947817,4203563⟩,
  ⟨3947693,4203446⟩,
  ⟨3947569,4203328⟩,
  ⟨3947445,4203211⟩,
  ⟨3947321,4203094⟩,
  ⟨3947197,4202977⟩,
  ⟨3947073,4202860⟩,
  ⟨3946949,4202743⟩,
  ⟨3946825,4202626⟩,
  ⟨3946701,4202509⟩,
  ⟨3946577,4202392⟩,
  ⟨3946454,4202275⟩,
  ⟨3946330,4202158⟩
]

theorem screenA198400Block03840_03872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03840 screenA198400Boundary03872 screenA198400Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3840 screenA198400Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03872_03904 : List CellEndpoint := [
  ⟨3946206,4202041⟩,
  ⟨3946082,4201924⟩,
  ⟨3945959,4201807⟩,
  ⟨3945835,4201690⟩,
  ⟨3945712,4201574⟩,
  ⟨3945588,4201457⟩,
  ⟨3945464,4201340⟩,
  ⟨3945341,4201223⟩,
  ⟨3945217,4201107⟩,
  ⟨3945094,4200990⟩,
  ⟨3944970,4200873⟩,
  ⟨3944847,4200757⟩,
  ⟨3944724,4200640⟩,
  ⟨3944600,4200523⟩,
  ⟨3944477,4200407⟩,
  ⟨3944354,4200290⟩,
  ⟨3944230,4200174⟩,
  ⟨3944107,4200058⟩,
  ⟨3943984,4199941⟩,
  ⟨3943861,4199825⟩,
  ⟨3943738,4199708⟩,
  ⟨3943614,4199592⟩,
  ⟨3943491,4199476⟩,
  ⟨3943368,4199359⟩,
  ⟨3943245,4199243⟩,
  ⟨3943122,4199127⟩,
  ⟨3942999,4199011⟩,
  ⟨3942876,4198894⟩,
  ⟨3942753,4198778⟩,
  ⟨3942630,4198662⟩,
  ⟨3942507,4198546⟩,
  ⟨3942385,4198430⟩
]

theorem screenA198400Block03872_03904 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03872 screenA198400Boundary03904 screenA198400Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3872 screenA198400Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03904_03936 : List CellEndpoint := [
  ⟨3942262,4198314⟩,
  ⟨3942139,4198198⟩,
  ⟨3942016,4198082⟩,
  ⟨3941893,4197966⟩,
  ⟨3941771,4197850⟩,
  ⟨3941648,4197734⟩,
  ⟨3941525,4197618⟩,
  ⟨3941403,4197502⟩,
  ⟨3941280,4197387⟩,
  ⟨3941158,4197271⟩,
  ⟨3941035,4197155⟩,
  ⟨3940913,4197039⟩,
  ⟨3940790,4196923⟩,
  ⟨3940668,4196808⟩,
  ⟨3940545,4196692⟩,
  ⟨3940423,4196576⟩,
  ⟨3940300,4196461⟩,
  ⟨3940178,4196345⟩,
  ⟨3940056,4196230⟩,
  ⟨3939933,4196114⟩,
  ⟨3939811,4195999⟩,
  ⟨3939689,4195883⟩,
  ⟨3939567,4195768⟩,
  ⟨3939444,4195652⟩,
  ⟨3939322,4195537⟩,
  ⟨3939200,4195421⟩,
  ⟨3939078,4195306⟩,
  ⟨3938956,4195191⟩,
  ⟨3938834,4195075⟩,
  ⟨3938712,4194960⟩,
  ⟨3938590,4194845⟩,
  ⟨3938468,4194730⟩
]

theorem screenA198400Block03904_03936 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03904 screenA198400Boundary03936 screenA198400Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3904 screenA198400Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03936_03968 : List CellEndpoint := [
  ⟨3938346,4194615⟩,
  ⟨3938224,4194499⟩,
  ⟨3938102,4194384⟩,
  ⟨3937980,4194269⟩,
  ⟨3937859,4194154⟩,
  ⟨3937737,4194039⟩,
  ⟨3937615,4193924⟩,
  ⟨3937493,4193809⟩,
  ⟨3937372,4193694⟩,
  ⟨3937250,4193579⟩,
  ⟨3937128,4193464⟩,
  ⟨3937007,4193349⟩,
  ⟨3936885,4193234⟩,
  ⟨3936763,4193119⟩,
  ⟨3936642,4193005⟩,
  ⟨3936520,4192890⟩,
  ⟨3936399,4192775⟩,
  ⟨3936277,4192660⟩,
  ⟨3936156,4192545⟩,
  ⟨3936034,4192431⟩,
  ⟨3935913,4192316⟩,
  ⟨3935792,4192201⟩,
  ⟨3935670,4192087⟩,
  ⟨3935549,4191972⟩,
  ⟨3935428,4191858⟩,
  ⟨3935307,4191743⟩,
  ⟨3935185,4191629⟩,
  ⟨3935064,4191514⟩,
  ⟨3934943,4191400⟩,
  ⟨3934822,4191285⟩,
  ⟨3934701,4191171⟩,
  ⟨3934580,4191056⟩
]

theorem screenA198400Block03936_03968 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03936 screenA198400Boundary03968 screenA198400Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3936 screenA198400Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03968_04000 : List CellEndpoint := [
  ⟨3934459,4190942⟩,
  ⟨3934337,4190828⟩,
  ⟨3934216,4190713⟩,
  ⟨3934096,4190599⟩,
  ⟨3933975,4190485⟩,
  ⟨3933854,4190371⟩,
  ⟨3933733,4190256⟩,
  ⟨3933612,4190142⟩,
  ⟨3933491,4190028⟩,
  ⟨3933370,4189914⟩,
  ⟨3933249,4189800⟩,
  ⟨3933129,4189686⟩,
  ⟨3933008,4189572⟩,
  ⟨3932887,4189458⟩,
  ⟨3932766,4189344⟩,
  ⟨3932646,4189230⟩,
  ⟨3932525,4189116⟩,
  ⟨3932405,4189002⟩,
  ⟨3932284,4188888⟩,
  ⟨3932163,4188774⟩,
  ⟨3932043,4188660⟩,
  ⟨3931922,4188546⟩,
  ⟨3931802,4188433⟩,
  ⟨3931682,4188319⟩,
  ⟨3931561,4188205⟩,
  ⟨3931441,4188091⟩,
  ⟨3931320,4187978⟩,
  ⟨3931200,4187864⟩,
  ⟨3931080,4187751⟩,
  ⟨3930959,4187637⟩,
  ⟨3930839,4187523⟩,
  ⟨3930719,4187410⟩
]

theorem screenA198400Block03968_04000 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03968 screenA198400Boundary04000 screenA198400Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3968 screenA198400Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04000_04032 : List CellEndpoint := [
  ⟨3930599,4187296⟩,
  ⟨3930479,4187183⟩,
  ⟨3930358,4187069⟩,
  ⟨3930238,4186956⟩,
  ⟨3930118,4186842⟩,
  ⟨3929998,4186729⟩,
  ⟨3929878,4186616⟩,
  ⟨3929758,4186502⟩,
  ⟨3929638,4186389⟩,
  ⟨3929518,4186276⟩,
  ⟨3929398,4186162⟩,
  ⟨3929278,4186049⟩,
  ⟨3929158,4185936⟩,
  ⟨3929039,4185823⟩,
  ⟨3928919,4185709⟩,
  ⟨3928799,4185596⟩,
  ⟨3928679,4185483⟩,
  ⟨3928559,4185370⟩,
  ⟨3928440,4185257⟩,
  ⟨3928320,4185144⟩,
  ⟨3928200,4185031⟩,
  ⟨3928081,4184918⟩,
  ⟨3927961,4184805⟩,
  ⟨3927842,4184692⟩,
  ⟨3927722,4184579⟩,
  ⟨3927602,4184466⟩,
  ⟨3927483,4184353⟩,
  ⟨3927363,4184240⟩,
  ⟨3927244,4184128⟩,
  ⟨3927125,4184015⟩,
  ⟨3927005,4183902⟩,
  ⟨3926886,4183789⟩
]

theorem screenA198400Block04000_04032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04000 screenA198400Boundary04032 screenA198400Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4000 screenA198400Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04032_04064 : List CellEndpoint := [
  ⟨3926766,4183677⟩,
  ⟨3926647,4183564⟩,
  ⟨3926528,4183451⟩,
  ⟨3926409,4183339⟩,
  ⟨3926289,4183226⟩,
  ⟨3926170,4183113⟩,
  ⟨3926051,4183001⟩,
  ⟨3925932,4182888⟩,
  ⟨3925813,4182776⟩,
  ⟨3925693,4182663⟩,
  ⟨3925574,4182551⟩,
  ⟨3925455,4182438⟩,
  ⟨3925336,4182326⟩,
  ⟨3925217,4182213⟩,
  ⟨3925098,4182101⟩,
  ⟨3924979,4181989⟩,
  ⟨3924860,4181876⟩,
  ⟨3924741,4181764⟩,
  ⟨3924623,4181652⟩,
  ⟨3924504,4181540⟩,
  ⟨3924385,4181427⟩,
  ⟨3924266,4181315⟩,
  ⟨3924147,4181203⟩,
  ⟨3924029,4181091⟩,
  ⟨3923910,4180979⟩,
  ⟨3923791,4180867⟩,
  ⟨3923672,4180755⟩,
  ⟨3923554,4180643⟩,
  ⟨3923435,4180531⟩,
  ⟨3923317,4180419⟩,
  ⟨3923198,4180307⟩,
  ⟨3923079,4180195⟩
]

theorem screenA198400Block04032_04064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04032 screenA198400Boundary04064 screenA198400Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4032 screenA198400Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04064_04096 : List CellEndpoint := [
  ⟨3922961,4180083⟩,
  ⟨3922842,4179971⟩,
  ⟨3922724,4179859⟩,
  ⟨3922606,4179747⟩,
  ⟨3922487,4179635⟩,
  ⟨3922369,4179523⟩,
  ⟨3922250,4179412⟩,
  ⟨3922132,4179300⟩,
  ⟨3922014,4179188⟩,
  ⟨3921895,4179077⟩,
  ⟨3921777,4178965⟩,
  ⟨3921659,4178853⟩,
  ⟨3921541,4178742⟩,
  ⟨3921423,4178630⟩,
  ⟨3921304,4178518⟩,
  ⟨3921186,4178407⟩,
  ⟨3921068,4178295⟩,
  ⟨3920950,4178184⟩,
  ⟨3920832,4178072⟩,
  ⟨3920714,4177961⟩,
  ⟨3920596,4177849⟩,
  ⟨3920478,4177738⟩,
  ⟨3920360,4177627⟩,
  ⟨3920242,4177515⟩,
  ⟨3920124,4177404⟩,
  ⟨3920006,4177293⟩,
  ⟨3919889,4177181⟩,
  ⟨3919771,4177070⟩,
  ⟨3919653,4176959⟩,
  ⟨3919535,4176848⟩,
  ⟨3919417,4176737⟩,
  ⟨3919300,4176625⟩
]

theorem screenA198400Block04064_04096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04064 screenA198400Boundary04096 screenA198400Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4064 screenA198400Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03584_03648 : List CellEndpoint := screenA198400Rows03584_03616++screenA198400Rows03616_03648
theorem screenA198400Block03584_03648 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03584 screenA198400Boundary03648 screenA198400Rows03584_03648 :=
  screenA198400Block03584_03616.append screenA198400Block03616_03648

def screenA198400Rows03648_03712 : List CellEndpoint := screenA198400Rows03648_03680++screenA198400Rows03680_03712
theorem screenA198400Block03648_03712 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03648 screenA198400Boundary03712 screenA198400Rows03648_03712 :=
  screenA198400Block03648_03680.append screenA198400Block03680_03712

def screenA198400Rows03584_03712 : List CellEndpoint := screenA198400Rows03584_03648++screenA198400Rows03648_03712
theorem screenA198400Block03584_03712 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03584 screenA198400Boundary03712 screenA198400Rows03584_03712 :=
  screenA198400Block03584_03648.append screenA198400Block03648_03712

def screenA198400Rows03712_03776 : List CellEndpoint := screenA198400Rows03712_03744++screenA198400Rows03744_03776
theorem screenA198400Block03712_03776 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03712 screenA198400Boundary03776 screenA198400Rows03712_03776 :=
  screenA198400Block03712_03744.append screenA198400Block03744_03776

def screenA198400Rows03776_03840 : List CellEndpoint := screenA198400Rows03776_03808++screenA198400Rows03808_03840
theorem screenA198400Block03776_03840 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03776 screenA198400Boundary03840 screenA198400Rows03776_03840 :=
  screenA198400Block03776_03808.append screenA198400Block03808_03840

def screenA198400Rows03712_03840 : List CellEndpoint := screenA198400Rows03712_03776++screenA198400Rows03776_03840
theorem screenA198400Block03712_03840 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03712 screenA198400Boundary03840 screenA198400Rows03712_03840 :=
  screenA198400Block03712_03776.append screenA198400Block03776_03840

def screenA198400Rows03584_03840 : List CellEndpoint := screenA198400Rows03584_03712++screenA198400Rows03712_03840
theorem screenA198400Block03584_03840 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03584 screenA198400Boundary03840 screenA198400Rows03584_03840 :=
  screenA198400Block03584_03712.append screenA198400Block03712_03840

def screenA198400Rows03840_03904 : List CellEndpoint := screenA198400Rows03840_03872++screenA198400Rows03872_03904
theorem screenA198400Block03840_03904 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03840 screenA198400Boundary03904 screenA198400Rows03840_03904 :=
  screenA198400Block03840_03872.append screenA198400Block03872_03904

def screenA198400Rows03904_03968 : List CellEndpoint := screenA198400Rows03904_03936++screenA198400Rows03936_03968
theorem screenA198400Block03904_03968 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03904 screenA198400Boundary03968 screenA198400Rows03904_03968 :=
  screenA198400Block03904_03936.append screenA198400Block03936_03968

def screenA198400Rows03840_03968 : List CellEndpoint := screenA198400Rows03840_03904++screenA198400Rows03904_03968
theorem screenA198400Block03840_03968 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03840 screenA198400Boundary03968 screenA198400Rows03840_03968 :=
  screenA198400Block03840_03904.append screenA198400Block03904_03968

def screenA198400Rows03968_04032 : List CellEndpoint := screenA198400Rows03968_04000++screenA198400Rows04000_04032
theorem screenA198400Block03968_04032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03968 screenA198400Boundary04032 screenA198400Rows03968_04032 :=
  screenA198400Block03968_04000.append screenA198400Block04000_04032

def screenA198400Rows04032_04096 : List CellEndpoint := screenA198400Rows04032_04064++screenA198400Rows04064_04096
theorem screenA198400Block04032_04096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04032 screenA198400Boundary04096 screenA198400Rows04032_04096 :=
  screenA198400Block04032_04064.append screenA198400Block04064_04096

def screenA198400Rows03968_04096 : List CellEndpoint := screenA198400Rows03968_04032++screenA198400Rows04032_04096
theorem screenA198400Block03968_04096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03968 screenA198400Boundary04096 screenA198400Rows03968_04096 :=
  screenA198400Block03968_04032.append screenA198400Block04032_04096

def screenA198400Rows03840_04096 : List CellEndpoint := screenA198400Rows03840_03968++screenA198400Rows03968_04096
theorem screenA198400Block03840_04096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03840 screenA198400Boundary04096 screenA198400Rows03840_04096 :=
  screenA198400Block03840_03968.append screenA198400Block03968_04096

def screenA198400Rows03584_04096 : List CellEndpoint := screenA198400Rows03584_03840++screenA198400Rows03840_04096
theorem screenA198400Block03584_04096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03584 screenA198400Boundary04096 screenA198400Rows03584_04096 :=
  screenA198400Block03584_03840.append screenA198400Block03840_04096

end V8.RealModel.ScreenGrid
