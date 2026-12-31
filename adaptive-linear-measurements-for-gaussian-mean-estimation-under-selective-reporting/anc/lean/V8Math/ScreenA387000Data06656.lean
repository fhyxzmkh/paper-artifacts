import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows06656_06688 : List CellEndpoint := [
  ⟨3854784,4115833⟩,
  ⟨3854710,4115764⟩,
  ⟨3854637,4115695⟩,
  ⟨3854563,4115625⟩,
  ⟨3854489,4115556⟩,
  ⟨3854416,4115487⟩,
  ⟨3854342,4115418⟩,
  ⟨3854269,4115348⟩,
  ⟨3854195,4115279⟩,
  ⟨3854121,4115210⟩,
  ⟨3854048,4115141⟩,
  ⟨3853974,4115072⟩,
  ⟨3853901,4115002⟩,
  ⟨3853827,4114933⟩,
  ⟨3853754,4114864⟩,
  ⟨3853680,4114795⟩,
  ⟨3853607,4114726⟩,
  ⟨3853533,4114657⟩,
  ⟨3853460,4114587⟩,
  ⟨3853386,4114518⟩,
  ⟨3853313,4114449⟩,
  ⟨3853239,4114380⟩,
  ⟨3853166,4114311⟩,
  ⟨3853093,4114242⟩,
  ⟨3853019,4114173⟩,
  ⟨3852946,4114104⟩,
  ⟨3852872,4114035⟩,
  ⟨3852799,4113966⟩,
  ⟨3852726,4113897⟩,
  ⟨3852652,4113828⟩,
  ⟨3852579,4113759⟩,
  ⟨3852505,4113690⟩
]

theorem screenA387000Block06656_06688 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06656 screenA387000Boundary06688 screenA387000Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6656 screenA387000Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06688_06720 : List CellEndpoint := [
  ⟨3852432,4113621⟩,
  ⟨3852359,4113552⟩,
  ⟨3852286,4113483⟩,
  ⟨3852212,4113414⟩,
  ⟨3852139,4113345⟩,
  ⟨3852066,4113276⟩,
  ⟨3851992,4113207⟩,
  ⟨3851919,4113138⟩,
  ⟨3851846,4113069⟩,
  ⟨3851773,4113000⟩,
  ⟨3851699,4112931⟩,
  ⟨3851626,4112862⟩,
  ⟨3851553,4112793⟩,
  ⟨3851480,4112724⟩,
  ⟨3851406,4112656⟩,
  ⟨3851333,4112587⟩,
  ⟨3851260,4112518⟩,
  ⟨3851187,4112449⟩,
  ⟨3851114,4112380⟩,
  ⟨3851041,4112311⟩,
  ⟨3850967,4112242⟩,
  ⟨3850894,4112174⟩,
  ⟨3850821,4112105⟩,
  ⟨3850748,4112036⟩,
  ⟨3850675,4111967⟩,
  ⟨3850602,4111899⟩,
  ⟨3850529,4111830⟩,
  ⟨3850456,4111761⟩,
  ⟨3850383,4111692⟩,
  ⟨3850309,4111624⟩,
  ⟨3850236,4111555⟩,
  ⟨3850163,4111486⟩
]

theorem screenA387000Block06688_06720 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06688 screenA387000Boundary06720 screenA387000Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6688 screenA387000Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06720_06752 : List CellEndpoint := [
  ⟨3850090,4111417⟩,
  ⟨3850017,4111349⟩,
  ⟨3849944,4111280⟩,
  ⟨3849871,4111211⟩,
  ⟨3849798,4111143⟩,
  ⟨3849725,4111074⟩,
  ⟨3849652,4111005⟩,
  ⟨3849579,4110937⟩,
  ⟨3849506,4110868⟩,
  ⟨3849433,4110799⟩,
  ⟨3849360,4110731⟩,
  ⟨3849287,4110662⟩,
  ⟨3849215,4110594⟩,
  ⟨3849142,4110525⟩,
  ⟨3849069,4110456⟩,
  ⟨3848996,4110388⟩,
  ⟨3848923,4110319⟩,
  ⟨3848850,4110251⟩,
  ⟨3848777,4110182⟩,
  ⟨3848704,4110114⟩,
  ⟨3848631,4110045⟩,
  ⟨3848559,4109977⟩,
  ⟨3848486,4109908⟩,
  ⟨3848413,4109840⟩,
  ⟨3848340,4109771⟩,
  ⟨3848267,4109703⟩,
  ⟨3848195,4109634⟩,
  ⟨3848122,4109566⟩,
  ⟨3848049,4109497⟩,
  ⟨3847976,4109429⟩,
  ⟨3847903,4109360⟩,
  ⟨3847831,4109292⟩
]

theorem screenA387000Block06720_06752 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06720 screenA387000Boundary06752 screenA387000Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6720 screenA387000Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06752_06784 : List CellEndpoint := [
  ⟨3847758,4109224⟩,
  ⟨3847685,4109155⟩,
  ⟨3847613,4109087⟩,
  ⟨3847540,4109018⟩,
  ⟨3847467,4108950⟩,
  ⟨3847394,4108882⟩,
  ⟨3847322,4108813⟩,
  ⟨3847249,4108745⟩,
  ⟨3847176,4108677⟩,
  ⟨3847104,4108608⟩,
  ⟨3847031,4108540⟩,
  ⟨3846959,4108472⟩,
  ⟨3846886,4108403⟩,
  ⟨3846813,4108335⟩,
  ⟨3846741,4108267⟩,
  ⟨3846668,4108198⟩,
  ⟨3846596,4108130⟩,
  ⟨3846523,4108062⟩,
  ⟨3846450,4107994⟩,
  ⟨3846378,4107925⟩,
  ⟨3846305,4107857⟩,
  ⟨3846233,4107789⟩,
  ⟨3846160,4107721⟩,
  ⟨3846088,4107652⟩,
  ⟨3846015,4107584⟩,
  ⟨3845943,4107516⟩,
  ⟨3845870,4107448⟩,
  ⟨3845798,4107380⟩,
  ⟨3845725,4107312⟩,
  ⟨3845653,4107243⟩,
  ⟨3845580,4107175⟩,
  ⟨3845508,4107107⟩
]

theorem screenA387000Block06752_06784 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06752 screenA387000Boundary06784 screenA387000Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6752 screenA387000Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06784_06816 : List CellEndpoint := [
  ⟨3845435,4107039⟩,
  ⟨3845363,4106971⟩,
  ⟨3845291,4106903⟩,
  ⟨3845218,4106835⟩,
  ⟨3845146,4106767⟩,
  ⟨3845073,4106699⟩,
  ⟨3845001,4106630⟩,
  ⟨3844929,4106562⟩,
  ⟨3844856,4106494⟩,
  ⟨3844784,4106426⟩,
  ⟨3844712,4106358⟩,
  ⟨3844639,4106290⟩,
  ⟨3844567,4106222⟩,
  ⟨3844495,4106154⟩,
  ⟨3844422,4106086⟩,
  ⟨3844350,4106018⟩,
  ⟨3844278,4105950⟩,
  ⟨3844206,4105882⟩,
  ⟨3844133,4105814⟩,
  ⟨3844061,4105746⟩,
  ⟨3843989,4105678⟩,
  ⟨3843917,4105610⟩,
  ⟨3843844,4105543⟩,
  ⟨3843772,4105475⟩,
  ⟨3843700,4105407⟩,
  ⟨3843628,4105339⟩,
  ⟨3843556,4105271⟩,
  ⟨3843483,4105203⟩,
  ⟨3843411,4105135⟩,
  ⟨3843339,4105067⟩,
  ⟨3843267,4104999⟩,
  ⟨3843195,4104932⟩
]

theorem screenA387000Block06784_06816 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06784 screenA387000Boundary06816 screenA387000Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6784 screenA387000Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06816_06848 : List CellEndpoint := [
  ⟨3843123,4104864⟩,
  ⟨3843050,4104796⟩,
  ⟨3842978,4104728⟩,
  ⟨3842906,4104660⟩,
  ⟨3842834,4104592⟩,
  ⟨3842762,4104525⟩,
  ⟨3842690,4104457⟩,
  ⟨3842618,4104389⟩,
  ⟨3842546,4104321⟩,
  ⟨3842474,4104254⟩,
  ⟨3842402,4104186⟩,
  ⟨3842330,4104118⟩,
  ⟨3842258,4104050⟩,
  ⟨3842186,4103983⟩,
  ⟨3842114,4103915⟩,
  ⟨3842042,4103847⟩,
  ⟨3841970,4103780⟩,
  ⟨3841898,4103712⟩,
  ⟨3841826,4103644⟩,
  ⟨3841754,4103577⟩,
  ⟨3841682,4103509⟩,
  ⟨3841610,4103441⟩,
  ⟨3841538,4103374⟩,
  ⟨3841466,4103306⟩,
  ⟨3841394,4103238⟩,
  ⟨3841322,4103171⟩,
  ⟨3841250,4103103⟩,
  ⟨3841178,4103035⟩,
  ⟨3841106,4102968⟩,
  ⟨3841034,4102900⟩,
  ⟨3840963,4102833⟩,
  ⟨3840891,4102765⟩
]

theorem screenA387000Block06816_06848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06816 screenA387000Boundary06848 screenA387000Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6816 screenA387000Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06848_06880 : List CellEndpoint := [
  ⟨3840819,4102698⟩,
  ⟨3840747,4102630⟩,
  ⟨3840675,4102563⟩,
  ⟨3840603,4102495⟩,
  ⟨3840532,4102428⟩,
  ⟨3840460,4102360⟩,
  ⟨3840388,4102292⟩,
  ⟨3840316,4102225⟩,
  ⟨3840244,4102158⟩,
  ⟨3840173,4102090⟩,
  ⟨3840101,4102023⟩,
  ⟨3840029,4101955⟩,
  ⟨3839957,4101888⟩,
  ⟨3839886,4101820⟩,
  ⟨3839814,4101753⟩,
  ⟨3839742,4101685⟩,
  ⟨3839671,4101618⟩,
  ⟨3839599,4101551⟩,
  ⟨3839527,4101483⟩,
  ⟨3839456,4101416⟩,
  ⟨3839384,4101348⟩,
  ⟨3839312,4101281⟩,
  ⟨3839241,4101214⟩,
  ⟨3839169,4101146⟩,
  ⟨3839097,4101079⟩,
  ⟨3839026,4101012⟩,
  ⟨3838954,4100944⟩,
  ⟨3838882,4100877⟩,
  ⟨3838811,4100810⟩,
  ⟨3838739,4100742⟩,
  ⟨3838668,4100675⟩,
  ⟨3838596,4100608⟩
]

theorem screenA387000Block06848_06880 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06848 screenA387000Boundary06880 screenA387000Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6848 screenA387000Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06880_06912 : List CellEndpoint := [
  ⟨3838525,4100541⟩,
  ⟨3838453,4100473⟩,
  ⟨3838382,4100406⟩,
  ⟨3838310,4100339⟩,
  ⟨3838238,4100272⟩,
  ⟨3838167,4100204⟩,
  ⟨3838095,4100137⟩,
  ⟨3838024,4100070⟩,
  ⟨3837953,4100003⟩,
  ⟨3837881,4099936⟩,
  ⟨3837810,4099868⟩,
  ⟨3837738,4099801⟩,
  ⟨3837667,4099734⟩,
  ⟨3837595,4099667⟩,
  ⟨3837524,4099600⟩,
  ⟨3837452,4099533⟩,
  ⟨3837381,4099465⟩,
  ⟨3837310,4099398⟩,
  ⟨3837238,4099331⟩,
  ⟨3837167,4099264⟩,
  ⟨3837095,4099197⟩,
  ⟨3837024,4099130⟩,
  ⟨3836953,4099063⟩,
  ⟨3836881,4098996⟩,
  ⟨3836810,4098929⟩,
  ⟨3836739,4098862⟩,
  ⟨3836667,4098795⟩,
  ⟨3836596,4098728⟩,
  ⟨3836525,4098661⟩,
  ⟨3836454,4098594⟩,
  ⟨3836382,4098526⟩,
  ⟨3836311,4098459⟩
]

theorem screenA387000Block06880_06912 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06880 screenA387000Boundary06912 screenA387000Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6880 screenA387000Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06912_06944 : List CellEndpoint := [
  ⟨3836240,4098393⟩,
  ⟨3836168,4098326⟩,
  ⟨3836097,4098259⟩,
  ⟨3836026,4098192⟩,
  ⟨3835955,4098125⟩,
  ⟨3835884,4098058⟩,
  ⟨3835812,4097991⟩,
  ⟨3835741,4097924⟩,
  ⟨3835670,4097857⟩,
  ⟨3835599,4097790⟩,
  ⟨3835528,4097723⟩,
  ⟨3835456,4097656⟩,
  ⟨3835385,4097589⟩,
  ⟨3835314,4097522⟩,
  ⟨3835243,4097456⟩,
  ⟨3835172,4097389⟩,
  ⟨3835101,4097322⟩,
  ⟨3835030,4097255⟩,
  ⟨3834959,4097188⟩,
  ⟨3834887,4097121⟩,
  ⟨3834816,4097054⟩,
  ⟨3834745,4096988⟩,
  ⟨3834674,4096921⟩,
  ⟨3834603,4096854⟩,
  ⟨3834532,4096787⟩,
  ⟨3834461,4096721⟩,
  ⟨3834390,4096654⟩,
  ⟨3834319,4096587⟩,
  ⟨3834248,4096520⟩,
  ⟨3834177,4096454⟩,
  ⟨3834106,4096387⟩,
  ⟨3834035,4096320⟩
]

theorem screenA387000Block06912_06944 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06912 screenA387000Boundary06944 screenA387000Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6912 screenA387000Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06944_06976 : List CellEndpoint := [
  ⟨3833964,4096253⟩,
  ⟨3833893,4096187⟩,
  ⟨3833822,4096120⟩,
  ⟨3833751,4096053⟩,
  ⟨3833680,4095987⟩,
  ⟨3833609,4095920⟩,
  ⟨3833538,4095853⟩,
  ⟨3833467,4095787⟩,
  ⟨3833396,4095720⟩,
  ⟨3833325,4095653⟩,
  ⟨3833255,4095587⟩,
  ⟨3833184,4095520⟩,
  ⟨3833113,4095453⟩,
  ⟨3833042,4095387⟩,
  ⟨3832971,4095320⟩,
  ⟨3832900,4095254⟩,
  ⟨3832829,4095187⟩,
  ⟨3832759,4095121⟩,
  ⟨3832688,4095054⟩,
  ⟨3832617,4094987⟩,
  ⟨3832546,4094921⟩,
  ⟨3832475,4094854⟩,
  ⟨3832405,4094788⟩,
  ⟨3832334,4094721⟩,
  ⟨3832263,4094655⟩,
  ⟨3832192,4094588⟩,
  ⟨3832121,4094522⟩,
  ⟨3832051,4094455⟩,
  ⟨3831980,4094389⟩,
  ⟨3831909,4094322⟩,
  ⟨3831839,4094256⟩,
  ⟨3831768,4094189⟩
]

theorem screenA387000Block06944_06976 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06944 screenA387000Boundary06976 screenA387000Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6944 screenA387000Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06976_07008 : List CellEndpoint := [
  ⟨3831697,4094123⟩,
  ⟨3831626,4094057⟩,
  ⟨3831556,4093990⟩,
  ⟨3831485,4093924⟩,
  ⟨3831414,4093857⟩,
  ⟨3831344,4093791⟩,
  ⟨3831273,4093725⟩,
  ⟨3831203,4093658⟩,
  ⟨3831132,4093592⟩,
  ⟨3831061,4093525⟩,
  ⟨3830991,4093459⟩,
  ⟨3830920,4093393⟩,
  ⟨3830849,4093326⟩,
  ⟨3830779,4093260⟩,
  ⟨3830708,4093194⟩,
  ⟨3830638,4093127⟩,
  ⟨3830567,4093061⟩,
  ⟨3830497,4092995⟩,
  ⟨3830426,4092929⟩,
  ⟨3830356,4092862⟩,
  ⟨3830285,4092796⟩,
  ⟨3830215,4092730⟩,
  ⟨3830144,4092663⟩,
  ⟨3830074,4092597⟩,
  ⟨3830003,4092531⟩,
  ⟨3829933,4092465⟩,
  ⟨3829862,4092399⟩,
  ⟨3829792,4092332⟩,
  ⟨3829721,4092266⟩,
  ⟨3829651,4092200⟩,
  ⟨3829580,4092134⟩,
  ⟨3829510,4092068⟩
]

theorem screenA387000Block06976_07008 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06976 screenA387000Boundary07008 screenA387000Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6976 screenA387000Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07008_07040 : List CellEndpoint := [
  ⟨3829440,4092001⟩,
  ⟨3829369,4091935⟩,
  ⟨3829299,4091869⟩,
  ⟨3829228,4091803⟩,
  ⟨3829158,4091737⟩,
  ⟨3829088,4091671⟩,
  ⟨3829017,4091605⟩,
  ⟨3828947,4091539⟩,
  ⟨3828877,4091472⟩,
  ⟨3828806,4091406⟩,
  ⟨3828736,4091340⟩,
  ⟨3828666,4091274⟩,
  ⟨3828595,4091208⟩,
  ⟨3828525,4091142⟩,
  ⟨3828455,4091076⟩,
  ⟨3828384,4091010⟩,
  ⟨3828314,4090944⟩,
  ⟨3828244,4090878⟩,
  ⟨3828174,4090812⟩,
  ⟨3828103,4090746⟩,
  ⟨3828033,4090680⟩,
  ⟨3827963,4090614⟩,
  ⟨3827893,4090548⟩,
  ⟨3827822,4090482⟩,
  ⟨3827752,4090416⟩,
  ⟨3827682,4090350⟩,
  ⟨3827612,4090284⟩,
  ⟨3827542,4090218⟩,
  ⟨3827471,4090152⟩,
  ⟨3827401,4090086⟩,
  ⟨3827331,4090020⟩,
  ⟨3827261,4089954⟩
]

theorem screenA387000Block07008_07040 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07008 screenA387000Boundary07040 screenA387000Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7008 screenA387000Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07040_07072 : List CellEndpoint := [
  ⟨3827191,4089889⟩,
  ⟨3827121,4089823⟩,
  ⟨3827051,4089757⟩,
  ⟨3826980,4089691⟩,
  ⟨3826910,4089625⟩,
  ⟨3826840,4089559⟩,
  ⟨3826770,4089493⟩,
  ⟨3826700,4089427⟩,
  ⟨3826630,4089362⟩,
  ⟨3826560,4089296⟩,
  ⟨3826490,4089230⟩,
  ⟨3826420,4089164⟩,
  ⟨3826350,4089098⟩,
  ⟨3826280,4089033⟩,
  ⟨3826210,4088967⟩,
  ⟨3826140,4088901⟩,
  ⟨3826070,4088835⟩,
  ⟨3826000,4088770⟩,
  ⟨3825930,4088704⟩,
  ⟨3825860,4088638⟩,
  ⟨3825790,4088572⟩,
  ⟨3825720,4088507⟩,
  ⟨3825650,4088441⟩,
  ⟨3825580,4088375⟩,
  ⟨3825510,4088310⟩,
  ⟨3825440,4088244⟩,
  ⟨3825370,4088178⟩,
  ⟨3825300,4088112⟩,
  ⟨3825230,4088047⟩,
  ⟨3825161,4087981⟩,
  ⟨3825091,4087916⟩,
  ⟨3825021,4087850⟩
]

theorem screenA387000Block07040_07072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07040 screenA387000Boundary07072 screenA387000Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7040 screenA387000Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07072_07104 : List CellEndpoint := [
  ⟨3824951,4087784⟩,
  ⟨3824881,4087719⟩,
  ⟨3824811,4087653⟩,
  ⟨3824741,4087587⟩,
  ⟨3824671,4087522⟩,
  ⟨3824602,4087456⟩,
  ⟨3824532,4087391⟩,
  ⟨3824462,4087325⟩,
  ⟨3824392,4087259⟩,
  ⟨3824322,4087194⟩,
  ⟨3824253,4087128⟩,
  ⟨3824183,4087063⟩,
  ⟨3824113,4086997⟩,
  ⟨3824043,4086932⟩,
  ⟨3823974,4086866⟩,
  ⟨3823904,4086801⟩,
  ⟨3823834,4086735⟩,
  ⟨3823764,4086670⟩,
  ⟨3823695,4086604⟩,
  ⟨3823625,4086539⟩,
  ⟨3823555,4086473⟩,
  ⟨3823486,4086408⟩,
  ⟨3823416,4086342⟩,
  ⟨3823346,4086277⟩,
  ⟨3823277,4086212⟩,
  ⟨3823207,4086146⟩,
  ⟨3823137,4086081⟩,
  ⟨3823068,4086015⟩,
  ⟨3822998,4085950⟩,
  ⟨3822929,4085885⟩,
  ⟨3822859,4085819⟩,
  ⟨3822789,4085754⟩
]

theorem screenA387000Block07072_07104 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07072 screenA387000Boundary07104 screenA387000Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7072 screenA387000Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07104_07136 : List CellEndpoint := [
  ⟨3822720,4085688⟩,
  ⟨3822650,4085623⟩,
  ⟨3822581,4085558⟩,
  ⟨3822511,4085492⟩,
  ⟨3822441,4085427⟩,
  ⟨3822372,4085362⟩,
  ⟨3822302,4085296⟩,
  ⟨3822233,4085231⟩,
  ⟨3822163,4085166⟩,
  ⟨3822094,4085101⟩,
  ⟨3822024,4085035⟩,
  ⟨3821955,4084970⟩,
  ⟨3821885,4084905⟩,
  ⟨3821816,4084839⟩,
  ⟨3821746,4084774⟩,
  ⟨3821677,4084709⟩,
  ⟨3821607,4084644⟩,
  ⟨3821538,4084579⟩,
  ⟨3821469,4084513⟩,
  ⟨3821399,4084448⟩,
  ⟨3821330,4084383⟩,
  ⟨3821260,4084318⟩,
  ⟨3821191,4084253⟩,
  ⟨3821122,4084187⟩,
  ⟨3821052,4084122⟩,
  ⟨3820983,4084057⟩,
  ⟨3820913,4083992⟩,
  ⟨3820844,4083927⟩,
  ⟨3820775,4083862⟩,
  ⟨3820705,4083796⟩,
  ⟨3820636,4083731⟩,
  ⟨3820567,4083666⟩
]

theorem screenA387000Block07104_07136 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07104 screenA387000Boundary07136 screenA387000Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7104 screenA387000Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows07136_07168 : List CellEndpoint := [
  ⟨3820497,4083601⟩,
  ⟨3820428,4083536⟩,
  ⟨3820359,4083471⟩,
  ⟨3820289,4083406⟩,
  ⟨3820220,4083341⟩,
  ⟨3820151,4083276⟩,
  ⟨3820082,4083211⟩,
  ⟨3820012,4083146⟩,
  ⟨3819943,4083081⟩,
  ⟨3819874,4083016⟩,
  ⟨3819805,4082951⟩,
  ⟨3819735,4082886⟩,
  ⟨3819666,4082821⟩,
  ⟨3819597,4082756⟩,
  ⟨3819528,4082691⟩,
  ⟨3819459,4082626⟩,
  ⟨3819389,4082561⟩,
  ⟨3819320,4082496⟩,
  ⟨3819251,4082431⟩,
  ⟨3819182,4082366⟩,
  ⟨3819113,4082301⟩,
  ⟨3819044,4082236⟩,
  ⟨3818974,4082171⟩,
  ⟨3818905,4082106⟩,
  ⟨3818836,4082041⟩,
  ⟨3818767,4081976⟩,
  ⟨3818698,4081911⟩,
  ⟨3818629,4081846⟩,
  ⟨3818560,4081782⟩,
  ⟨3818491,4081717⟩,
  ⟨3818422,4081652⟩,
  ⟨3818353,4081587⟩
]

theorem screenA387000Block07136_07168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07136 screenA387000Boundary07168 screenA387000Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 7136 screenA387000Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06656_06720 : List CellEndpoint := screenA387000Rows06656_06688++screenA387000Rows06688_06720
theorem screenA387000Block06656_06720 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06656 screenA387000Boundary06720 screenA387000Rows06656_06720 :=
  screenA387000Block06656_06688.append screenA387000Block06688_06720

def screenA387000Rows06720_06784 : List CellEndpoint := screenA387000Rows06720_06752++screenA387000Rows06752_06784
theorem screenA387000Block06720_06784 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06720 screenA387000Boundary06784 screenA387000Rows06720_06784 :=
  screenA387000Block06720_06752.append screenA387000Block06752_06784

def screenA387000Rows06656_06784 : List CellEndpoint := screenA387000Rows06656_06720++screenA387000Rows06720_06784
theorem screenA387000Block06656_06784 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06656 screenA387000Boundary06784 screenA387000Rows06656_06784 :=
  screenA387000Block06656_06720.append screenA387000Block06720_06784

def screenA387000Rows06784_06848 : List CellEndpoint := screenA387000Rows06784_06816++screenA387000Rows06816_06848
theorem screenA387000Block06784_06848 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06784 screenA387000Boundary06848 screenA387000Rows06784_06848 :=
  screenA387000Block06784_06816.append screenA387000Block06816_06848

def screenA387000Rows06848_06912 : List CellEndpoint := screenA387000Rows06848_06880++screenA387000Rows06880_06912
theorem screenA387000Block06848_06912 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06848 screenA387000Boundary06912 screenA387000Rows06848_06912 :=
  screenA387000Block06848_06880.append screenA387000Block06880_06912

def screenA387000Rows06784_06912 : List CellEndpoint := screenA387000Rows06784_06848++screenA387000Rows06848_06912
theorem screenA387000Block06784_06912 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06784 screenA387000Boundary06912 screenA387000Rows06784_06912 :=
  screenA387000Block06784_06848.append screenA387000Block06848_06912

def screenA387000Rows06656_06912 : List CellEndpoint := screenA387000Rows06656_06784++screenA387000Rows06784_06912
theorem screenA387000Block06656_06912 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06656 screenA387000Boundary06912 screenA387000Rows06656_06912 :=
  screenA387000Block06656_06784.append screenA387000Block06784_06912

def screenA387000Rows06912_06976 : List CellEndpoint := screenA387000Rows06912_06944++screenA387000Rows06944_06976
theorem screenA387000Block06912_06976 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06912 screenA387000Boundary06976 screenA387000Rows06912_06976 :=
  screenA387000Block06912_06944.append screenA387000Block06944_06976

def screenA387000Rows06976_07040 : List CellEndpoint := screenA387000Rows06976_07008++screenA387000Rows07008_07040
theorem screenA387000Block06976_07040 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06976 screenA387000Boundary07040 screenA387000Rows06976_07040 :=
  screenA387000Block06976_07008.append screenA387000Block07008_07040

def screenA387000Rows06912_07040 : List CellEndpoint := screenA387000Rows06912_06976++screenA387000Rows06976_07040
theorem screenA387000Block06912_07040 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06912 screenA387000Boundary07040 screenA387000Rows06912_07040 :=
  screenA387000Block06912_06976.append screenA387000Block06976_07040

def screenA387000Rows07040_07104 : List CellEndpoint := screenA387000Rows07040_07072++screenA387000Rows07072_07104
theorem screenA387000Block07040_07104 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07040 screenA387000Boundary07104 screenA387000Rows07040_07104 :=
  screenA387000Block07040_07072.append screenA387000Block07072_07104

def screenA387000Rows07104_07168 : List CellEndpoint := screenA387000Rows07104_07136++screenA387000Rows07136_07168
theorem screenA387000Block07104_07168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07104 screenA387000Boundary07168 screenA387000Rows07104_07168 :=
  screenA387000Block07104_07136.append screenA387000Block07136_07168

def screenA387000Rows07040_07168 : List CellEndpoint := screenA387000Rows07040_07104++screenA387000Rows07104_07168
theorem screenA387000Block07040_07168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07040 screenA387000Boundary07168 screenA387000Rows07040_07168 :=
  screenA387000Block07040_07104.append screenA387000Block07104_07168

def screenA387000Rows06912_07168 : List CellEndpoint := screenA387000Rows06912_07040++screenA387000Rows07040_07168
theorem screenA387000Block06912_07168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06912 screenA387000Boundary07168 screenA387000Rows06912_07168 :=
  screenA387000Block06912_07040.append screenA387000Block07040_07168

def screenA387000Rows06656_07168 : List CellEndpoint := screenA387000Rows06656_06912++screenA387000Rows06912_07168
theorem screenA387000Block06656_07168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06656 screenA387000Boundary07168 screenA387000Rows06656_07168 :=
  screenA387000Block06656_06912.append screenA387000Block06912_07168

end V8.RealModel.ScreenGrid
