import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows08704_08736 : List CellEndpoint := [
  ⟨3720843,3990367⟩,
  ⟨3720784,3990312⟩,
  ⟨3720726,3990258⟩,
  ⟨3720667,3990203⟩,
  ⟨3720609,3990149⟩,
  ⟨3720550,3990094⟩,
  ⟨3720492,3990040⟩,
  ⟨3720433,3989985⟩,
  ⟨3720375,3989931⟩,
  ⟨3720316,3989877⟩,
  ⟨3720258,3989822⟩,
  ⟨3720199,3989768⟩,
  ⟨3720141,3989713⟩,
  ⟨3720083,3989659⟩,
  ⟨3720024,3989604⟩,
  ⟨3719966,3989550⟩,
  ⟨3719907,3989496⟩,
  ⟨3719849,3989441⟩,
  ⟨3719790,3989387⟩,
  ⟨3719732,3989332⟩,
  ⟨3719674,3989278⟩,
  ⟨3719615,3989224⟩,
  ⟨3719557,3989169⟩,
  ⟨3719498,3989115⟩,
  ⟨3719440,3989060⟩,
  ⟨3719382,3989006⟩,
  ⟨3719323,3988952⟩,
  ⟨3719265,3988897⟩,
  ⟨3719207,3988843⟩,
  ⟨3719148,3988789⟩,
  ⟨3719090,3988734⟩,
  ⟨3719032,3988680⟩
]

theorem screenA387000Block08704_08736 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08704 screenA387000Boundary08736 screenA387000Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8704 screenA387000Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08736_08768 : List CellEndpoint := [
  ⟨3718973,3988626⟩,
  ⟨3718915,3988571⟩,
  ⟨3718857,3988517⟩,
  ⟨3718798,3988463⟩,
  ⟨3718740,3988409⟩,
  ⟨3718682,3988354⟩,
  ⟨3718623,3988300⟩,
  ⟨3718565,3988246⟩,
  ⟨3718507,3988191⟩,
  ⟨3718448,3988137⟩,
  ⟨3718390,3988083⟩,
  ⟨3718332,3988029⟩,
  ⟨3718274,3987974⟩,
  ⟨3718215,3987920⟩,
  ⟨3718157,3987866⟩,
  ⟨3718099,3987812⟩,
  ⟨3718041,3987757⟩,
  ⟨3717982,3987703⟩,
  ⟨3717924,3987649⟩,
  ⟨3717866,3987595⟩,
  ⟨3717808,3987541⟩,
  ⟨3717749,3987486⟩,
  ⟨3717691,3987432⟩,
  ⟨3717633,3987378⟩,
  ⟨3717575,3987324⟩,
  ⟨3717517,3987270⟩,
  ⟨3717458,3987215⟩,
  ⟨3717400,3987161⟩,
  ⟨3717342,3987107⟩,
  ⟨3717284,3987053⟩,
  ⟨3717226,3986999⟩,
  ⟨3717167,3986945⟩
]

theorem screenA387000Block08736_08768 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08736 screenA387000Boundary08768 screenA387000Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8736 screenA387000Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08768_08800 : List CellEndpoint := [
  ⟨3717109,3986890⟩,
  ⟨3717051,3986836⟩,
  ⟨3716993,3986782⟩,
  ⟨3716935,3986728⟩,
  ⟨3716877,3986674⟩,
  ⟨3716819,3986620⟩,
  ⟨3716760,3986566⟩,
  ⟨3716702,3986512⟩,
  ⟨3716644,3986457⟩,
  ⟨3716586,3986403⟩,
  ⟨3716528,3986349⟩,
  ⟨3716470,3986295⟩,
  ⟨3716412,3986241⟩,
  ⟨3716354,3986187⟩,
  ⟨3716296,3986133⟩,
  ⟨3716238,3986079⟩,
  ⟨3716179,3986025⟩,
  ⟨3716121,3985971⟩,
  ⟨3716063,3985917⟩,
  ⟨3716005,3985863⟩,
  ⟨3715947,3985809⟩,
  ⟨3715889,3985755⟩,
  ⟨3715831,3985701⟩,
  ⟨3715773,3985647⟩,
  ⟨3715715,3985593⟩,
  ⟨3715657,3985539⟩,
  ⟨3715599,3985485⟩,
  ⟨3715541,3985431⟩,
  ⟨3715483,3985377⟩,
  ⟨3715425,3985323⟩,
  ⟨3715367,3985269⟩,
  ⟨3715309,3985215⟩
]

theorem screenA387000Block08768_08800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08768 screenA387000Boundary08800 screenA387000Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8768 screenA387000Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08800_08832 : List CellEndpoint := [
  ⟨3715251,3985161⟩,
  ⟨3715193,3985107⟩,
  ⟨3715135,3985053⟩,
  ⟨3715077,3984999⟩,
  ⟨3715019,3984945⟩,
  ⟨3714961,3984891⟩,
  ⟨3714903,3984837⟩,
  ⟨3714845,3984783⟩,
  ⟨3714787,3984729⟩,
  ⟨3714729,3984675⟩,
  ⟨3714672,3984621⟩,
  ⟨3714614,3984567⟩,
  ⟨3714556,3984514⟩,
  ⟨3714498,3984460⟩,
  ⟨3714440,3984406⟩,
  ⟨3714382,3984352⟩,
  ⟨3714324,3984298⟩,
  ⟨3714266,3984244⟩,
  ⟨3714208,3984190⟩,
  ⟨3714150,3984136⟩,
  ⟨3714093,3984083⟩,
  ⟨3714035,3984029⟩,
  ⟨3713977,3983975⟩,
  ⟨3713919,3983921⟩,
  ⟨3713861,3983867⟩,
  ⟨3713803,3983813⟩,
  ⟨3713745,3983759⟩,
  ⟨3713688,3983706⟩,
  ⟨3713630,3983652⟩,
  ⟨3713572,3983598⟩,
  ⟨3713514,3983544⟩,
  ⟨3713456,3983490⟩
]

theorem screenA387000Block08800_08832 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08800 screenA387000Boundary08832 screenA387000Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8800 screenA387000Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08832_08864 : List CellEndpoint := [
  ⟨3713399,3983437⟩,
  ⟨3713341,3983383⟩,
  ⟨3713283,3983329⟩,
  ⟨3713225,3983275⟩,
  ⟨3713167,3983221⟩,
  ⟨3713110,3983168⟩,
  ⟨3713052,3983114⟩,
  ⟨3712994,3983060⟩,
  ⟨3712936,3983006⟩,
  ⟨3712878,3982953⟩,
  ⟨3712821,3982899⟩,
  ⟨3712763,3982845⟩,
  ⟨3712705,3982792⟩,
  ⟨3712647,3982738⟩,
  ⟨3712590,3982684⟩,
  ⟨3712532,3982630⟩,
  ⟨3712474,3982577⟩,
  ⟨3712417,3982523⟩,
  ⟨3712359,3982469⟩,
  ⟨3712301,3982416⟩,
  ⟨3712243,3982362⟩,
  ⟨3712186,3982308⟩,
  ⟨3712128,3982255⟩,
  ⟨3712070,3982201⟩,
  ⟨3712013,3982147⟩,
  ⟨3711955,3982094⟩,
  ⟨3711897,3982040⟩,
  ⟨3711840,3981986⟩,
  ⟨3711782,3981933⟩,
  ⟨3711724,3981879⟩,
  ⟨3711667,3981825⟩,
  ⟨3711609,3981772⟩
]

theorem screenA387000Block08832_08864 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08832 screenA387000Boundary08864 screenA387000Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8832 screenA387000Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08864_08896 : List CellEndpoint := [
  ⟨3711552,3981718⟩,
  ⟨3711494,3981664⟩,
  ⟨3711436,3981611⟩,
  ⟨3711379,3981557⟩,
  ⟨3711321,3981504⟩,
  ⟨3711263,3981450⟩,
  ⟨3711206,3981396⟩,
  ⟨3711148,3981343⟩,
  ⟨3711091,3981289⟩,
  ⟨3711033,3981236⟩,
  ⟨3710975,3981182⟩,
  ⟨3710918,3981129⟩,
  ⟨3710860,3981075⟩,
  ⟨3710803,3981022⟩,
  ⟨3710745,3980968⟩,
  ⟨3710688,3980914⟩,
  ⟨3710630,3980861⟩,
  ⟨3710573,3980807⟩,
  ⟨3710515,3980754⟩,
  ⟨3710457,3980700⟩,
  ⟨3710400,3980647⟩,
  ⟨3710342,3980593⟩,
  ⟨3710285,3980540⟩,
  ⟨3710227,3980486⟩,
  ⟨3710170,3980433⟩,
  ⟨3710112,3980379⟩,
  ⟨3710055,3980326⟩,
  ⟨3709997,3980272⟩,
  ⟨3709940,3980219⟩,
  ⟨3709882,3980165⟩,
  ⟨3709825,3980112⟩,
  ⟨3709768,3980059⟩
]

theorem screenA387000Block08864_08896 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08864 screenA387000Boundary08896 screenA387000Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8864 screenA387000Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08896_08928 : List CellEndpoint := [
  ⟨3709710,3980005⟩,
  ⟨3709653,3979952⟩,
  ⟨3709595,3979898⟩,
  ⟨3709538,3979845⟩,
  ⟨3709480,3979791⟩,
  ⟨3709423,3979738⟩,
  ⟨3709365,3979685⟩,
  ⟨3709308,3979631⟩,
  ⟨3709251,3979578⟩,
  ⟨3709193,3979524⟩,
  ⟨3709136,3979471⟩,
  ⟨3709078,3979418⟩,
  ⟨3709021,3979364⟩,
  ⟨3708964,3979311⟩,
  ⟨3708906,3979257⟩,
  ⟨3708849,3979204⟩,
  ⟨3708791,3979151⟩,
  ⟨3708734,3979097⟩,
  ⟨3708677,3979044⟩,
  ⟨3708619,3978991⟩,
  ⟨3708562,3978937⟩,
  ⟨3708505,3978884⟩,
  ⟨3708447,3978831⟩,
  ⟨3708390,3978777⟩,
  ⟨3708333,3978724⟩,
  ⟨3708275,3978671⟩,
  ⟨3708218,3978617⟩,
  ⟨3708161,3978564⟩,
  ⟨3708103,3978511⟩,
  ⟨3708046,3978457⟩,
  ⟨3707989,3978404⟩,
  ⟨3707931,3978351⟩
]

theorem screenA387000Block08896_08928 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08896 screenA387000Boundary08928 screenA387000Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8896 screenA387000Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08928_08960 : List CellEndpoint := [
  ⟨3707874,3978298⟩,
  ⟨3707817,3978244⟩,
  ⟨3707760,3978191⟩,
  ⟨3707702,3978138⟩,
  ⟨3707645,3978085⟩,
  ⟨3707588,3978031⟩,
  ⟨3707531,3977978⟩,
  ⟨3707473,3977925⟩,
  ⟨3707416,3977872⟩,
  ⟨3707359,3977818⟩,
  ⟨3707302,3977765⟩,
  ⟨3707244,3977712⟩,
  ⟨3707187,3977659⟩,
  ⟨3707130,3977605⟩,
  ⟨3707073,3977552⟩,
  ⟨3707016,3977499⟩,
  ⟨3706958,3977446⟩,
  ⟨3706901,3977393⟩,
  ⟨3706844,3977340⟩,
  ⟨3706787,3977286⟩,
  ⟨3706730,3977233⟩,
  ⟨3706672,3977180⟩,
  ⟨3706615,3977127⟩,
  ⟨3706558,3977074⟩,
  ⟨3706501,3977021⟩,
  ⟨3706444,3976967⟩,
  ⟨3706387,3976914⟩,
  ⟨3706329,3976861⟩,
  ⟨3706272,3976808⟩,
  ⟨3706215,3976755⟩,
  ⟨3706158,3976702⟩,
  ⟨3706101,3976649⟩
]

theorem screenA387000Block08928_08960 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08928 screenA387000Boundary08960 screenA387000Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8928 screenA387000Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08960_08992 : List CellEndpoint := [
  ⟨3706044,3976596⟩,
  ⟨3705987,3976542⟩,
  ⟨3705930,3976489⟩,
  ⟨3705872,3976436⟩,
  ⟨3705815,3976383⟩,
  ⟨3705758,3976330⟩,
  ⟨3705701,3976277⟩,
  ⟨3705644,3976224⟩,
  ⟨3705587,3976171⟩,
  ⟨3705530,3976118⟩,
  ⟨3705473,3976065⟩,
  ⟨3705416,3976012⟩,
  ⟨3705359,3975959⟩,
  ⟨3705302,3975906⟩,
  ⟨3705245,3975853⟩,
  ⟨3705188,3975800⟩,
  ⟨3705131,3975747⟩,
  ⟨3705074,3975694⟩,
  ⟨3705017,3975640⟩,
  ⟨3704960,3975587⟩,
  ⟨3704903,3975534⟩,
  ⟨3704845,3975481⟩,
  ⟨3704788,3975428⟩,
  ⟨3704731,3975376⟩,
  ⟨3704674,3975323⟩,
  ⟨3704618,3975270⟩,
  ⟨3704561,3975217⟩,
  ⟨3704504,3975164⟩,
  ⟨3704447,3975111⟩,
  ⟨3704390,3975058⟩,
  ⟨3704333,3975005⟩,
  ⟨3704276,3974952⟩
]

theorem screenA387000Block08960_08992 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08960 screenA387000Boundary08992 screenA387000Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8960 screenA387000Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08992_09024 : List CellEndpoint := [
  ⟨3704219,3974899⟩,
  ⟨3704162,3974846⟩,
  ⟨3704105,3974793⟩,
  ⟨3704048,3974740⟩,
  ⟨3703991,3974687⟩,
  ⟨3703934,3974634⟩,
  ⟨3703877,3974581⟩,
  ⟨3703820,3974528⟩,
  ⟨3703763,3974476⟩,
  ⟨3703706,3974423⟩,
  ⟨3703650,3974370⟩,
  ⟨3703593,3974317⟩,
  ⟨3703536,3974264⟩,
  ⟨3703479,3974211⟩,
  ⟨3703422,3974158⟩,
  ⟨3703365,3974105⟩,
  ⟨3703308,3974053⟩,
  ⟨3703251,3974000⟩,
  ⟨3703195,3973947⟩,
  ⟨3703138,3973894⟩,
  ⟨3703081,3973841⟩,
  ⟨3703024,3973788⟩,
  ⟨3702967,3973736⟩,
  ⟨3702910,3973683⟩,
  ⟨3702854,3973630⟩,
  ⟨3702797,3973577⟩,
  ⟨3702740,3973524⟩,
  ⟨3702683,3973472⟩,
  ⟨3702626,3973419⟩,
  ⟨3702570,3973366⟩,
  ⟨3702513,3973313⟩,
  ⟨3702456,3973260⟩
]

theorem screenA387000Block08992_09024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08992 screenA387000Boundary09024 screenA387000Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 8992 screenA387000Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09024_09056 : List CellEndpoint := [
  ⟨3702399,3973208⟩,
  ⟨3702342,3973155⟩,
  ⟨3702286,3973102⟩,
  ⟨3702229,3973049⟩,
  ⟨3702172,3972997⟩,
  ⟨3702115,3972944⟩,
  ⟨3702059,3972891⟩,
  ⟨3702002,3972838⟩,
  ⟨3701945,3972786⟩,
  ⟨3701888,3972733⟩,
  ⟨3701832,3972680⟩,
  ⟨3701775,3972627⟩,
  ⟨3701718,3972575⟩,
  ⟨3701662,3972522⟩,
  ⟨3701605,3972469⟩,
  ⟨3701548,3972417⟩,
  ⟨3701491,3972364⟩,
  ⟨3701435,3972311⟩,
  ⟨3701378,3972259⟩,
  ⟨3701321,3972206⟩,
  ⟨3701265,3972153⟩,
  ⟨3701208,3972101⟩,
  ⟨3701151,3972048⟩,
  ⟨3701095,3971995⟩,
  ⟨3701038,3971943⟩,
  ⟨3700981,3971890⟩,
  ⟨3700925,3971837⟩,
  ⟨3700868,3971785⟩,
  ⟨3700811,3971732⟩,
  ⟨3700755,3971680⟩,
  ⟨3700698,3971627⟩,
  ⟨3700642,3971574⟩
]

theorem screenA387000Block09024_09056 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09024 screenA387000Boundary09056 screenA387000Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9024 screenA387000Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09056_09088 : List CellEndpoint := [
  ⟨3700585,3971522⟩,
  ⟨3700528,3971469⟩,
  ⟨3700472,3971416⟩,
  ⟨3700415,3971364⟩,
  ⟨3700359,3971311⟩,
  ⟨3700302,3971259⟩,
  ⟨3700245,3971206⟩,
  ⟨3700189,3971154⟩,
  ⟨3700132,3971101⟩,
  ⟨3700076,3971048⟩,
  ⟨3700019,3970996⟩,
  ⟨3699963,3970943⟩,
  ⟨3699906,3970891⟩,
  ⟨3699849,3970838⟩,
  ⟨3699793,3970786⟩,
  ⟨3699736,3970733⟩,
  ⟨3699680,3970681⟩,
  ⟨3699623,3970628⟩,
  ⟨3699567,3970576⟩,
  ⟨3699510,3970523⟩,
  ⟨3699454,3970471⟩,
  ⟨3699397,3970418⟩,
  ⟨3699341,3970366⟩,
  ⟨3699284,3970313⟩,
  ⟨3699228,3970261⟩,
  ⟨3699171,3970208⟩,
  ⟨3699115,3970156⟩,
  ⟨3699058,3970103⟩,
  ⟨3699002,3970051⟩,
  ⟨3698945,3969998⟩,
  ⟨3698889,3969946⟩,
  ⟨3698832,3969894⟩
]

theorem screenA387000Block09056_09088 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09056 screenA387000Boundary09088 screenA387000Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9056 screenA387000Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09088_09120 : List CellEndpoint := [
  ⟨3698776,3969841⟩,
  ⟨3698720,3969789⟩,
  ⟨3698663,3969736⟩,
  ⟨3698607,3969684⟩,
  ⟨3698550,3969631⟩,
  ⟨3698494,3969579⟩,
  ⟨3698437,3969527⟩,
  ⟨3698381,3969474⟩,
  ⟨3698325,3969422⟩,
  ⟨3698268,3969369⟩,
  ⟨3698212,3969317⟩,
  ⟨3698155,3969265⟩,
  ⟨3698099,3969212⟩,
  ⟨3698043,3969160⟩,
  ⟨3697986,3969107⟩,
  ⟨3697930,3969055⟩,
  ⟨3697874,3969003⟩,
  ⟨3697817,3968950⟩,
  ⟨3697761,3968898⟩,
  ⟨3697704,3968846⟩,
  ⟨3697648,3968793⟩,
  ⟨3697592,3968741⟩,
  ⟨3697535,3968689⟩,
  ⟨3697479,3968636⟩,
  ⟨3697423,3968584⟩,
  ⟨3697366,3968532⟩,
  ⟨3697310,3968479⟩,
  ⟨3697254,3968427⟩,
  ⟨3697198,3968375⟩,
  ⟨3697141,3968323⟩,
  ⟨3697085,3968270⟩,
  ⟨3697029,3968218⟩
]

theorem screenA387000Block09088_09120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09088 screenA387000Boundary09120 screenA387000Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9088 screenA387000Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09120_09152 : List CellEndpoint := [
  ⟨3696972,3968166⟩,
  ⟨3696916,3968113⟩,
  ⟨3696860,3968061⟩,
  ⟨3696804,3968009⟩,
  ⟨3696747,3967957⟩,
  ⟨3696691,3967904⟩,
  ⟨3696635,3967852⟩,
  ⟨3696578,3967800⟩,
  ⟨3696522,3967748⟩,
  ⟨3696466,3967695⟩,
  ⟨3696410,3967643⟩,
  ⟨3696354,3967591⟩,
  ⟨3696297,3967539⟩,
  ⟨3696241,3967487⟩,
  ⟨3696185,3967434⟩,
  ⟨3696129,3967382⟩,
  ⟨3696073,3967330⟩,
  ⟨3696016,3967278⟩,
  ⟨3695960,3967226⟩,
  ⟨3695904,3967173⟩,
  ⟨3695848,3967121⟩,
  ⟨3695792,3967069⟩,
  ⟨3695735,3967017⟩,
  ⟨3695679,3966965⟩,
  ⟨3695623,3966913⟩,
  ⟨3695567,3966860⟩,
  ⟨3695511,3966808⟩,
  ⟨3695455,3966756⟩,
  ⟨3695399,3966704⟩,
  ⟨3695342,3966652⟩,
  ⟨3695286,3966600⟩,
  ⟨3695230,3966548⟩
]

theorem screenA387000Block09120_09152 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09120 screenA387000Boundary09152 screenA387000Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9120 screenA387000Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09152_09184 : List CellEndpoint := [
  ⟨3695174,3966496⟩,
  ⟨3695118,3966443⟩,
  ⟨3695062,3966391⟩,
  ⟨3695006,3966339⟩,
  ⟨3694950,3966287⟩,
  ⟨3694894,3966235⟩,
  ⟨3694837,3966183⟩,
  ⟨3694781,3966131⟩,
  ⟨3694725,3966079⟩,
  ⟨3694669,3966027⟩,
  ⟨3694613,3965975⟩,
  ⟨3694557,3965923⟩,
  ⟨3694501,3965871⟩,
  ⟨3694445,3965819⟩,
  ⟨3694389,3965767⟩,
  ⟨3694333,3965715⟩,
  ⟨3694277,3965662⟩,
  ⟨3694221,3965610⟩,
  ⟨3694165,3965558⟩,
  ⟨3694109,3965506⟩,
  ⟨3694053,3965454⟩,
  ⟨3693997,3965402⟩,
  ⟨3693941,3965350⟩,
  ⟨3693885,3965298⟩,
  ⟨3693829,3965246⟩,
  ⟨3693773,3965194⟩,
  ⟨3693717,3965142⟩,
  ⟨3693661,3965090⟩,
  ⟨3693605,3965039⟩,
  ⟨3693549,3964987⟩,
  ⟨3693493,3964935⟩,
  ⟨3693437,3964883⟩
]

theorem screenA387000Block09152_09184 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09152 screenA387000Boundary09184 screenA387000Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9152 screenA387000Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09184_09216 : List CellEndpoint := [
  ⟨3693381,3964831⟩,
  ⟨3693325,3964779⟩,
  ⟨3693269,3964727⟩,
  ⟨3693213,3964675⟩,
  ⟨3693157,3964623⟩,
  ⟨3693101,3964571⟩,
  ⟨3693045,3964519⟩,
  ⟨3692989,3964467⟩,
  ⟨3692933,3964415⟩,
  ⟨3692877,3964363⟩,
  ⟨3692822,3964311⟩,
  ⟨3692766,3964260⟩,
  ⟨3692710,3964208⟩,
  ⟨3692654,3964156⟩,
  ⟨3692598,3964104⟩,
  ⟨3692542,3964052⟩,
  ⟨3692486,3964000⟩,
  ⟨3692430,3963948⟩,
  ⟨3692374,3963896⟩,
  ⟨3692319,3963845⟩,
  ⟨3692263,3963793⟩,
  ⟨3692207,3963741⟩,
  ⟨3692151,3963689⟩,
  ⟨3692095,3963637⟩,
  ⟨3692039,3963585⟩,
  ⟨3691984,3963534⟩,
  ⟨3691928,3963482⟩,
  ⟨3691872,3963430⟩,
  ⟨3691816,3963378⟩,
  ⟨3691760,3963326⟩,
  ⟨3691704,3963275⟩,
  ⟨3691649,3963223⟩
]

theorem screenA387000Block09184_09216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09184 screenA387000Boundary09216 screenA387000Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9184 screenA387000Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows08704_08768 : List CellEndpoint := screenA387000Rows08704_08736++screenA387000Rows08736_08768
theorem screenA387000Block08704_08768 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08704 screenA387000Boundary08768 screenA387000Rows08704_08768 :=
  screenA387000Block08704_08736.append screenA387000Block08736_08768

def screenA387000Rows08768_08832 : List CellEndpoint := screenA387000Rows08768_08800++screenA387000Rows08800_08832
theorem screenA387000Block08768_08832 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08768 screenA387000Boundary08832 screenA387000Rows08768_08832 :=
  screenA387000Block08768_08800.append screenA387000Block08800_08832

def screenA387000Rows08704_08832 : List CellEndpoint := screenA387000Rows08704_08768++screenA387000Rows08768_08832
theorem screenA387000Block08704_08832 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08704 screenA387000Boundary08832 screenA387000Rows08704_08832 :=
  screenA387000Block08704_08768.append screenA387000Block08768_08832

def screenA387000Rows08832_08896 : List CellEndpoint := screenA387000Rows08832_08864++screenA387000Rows08864_08896
theorem screenA387000Block08832_08896 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08832 screenA387000Boundary08896 screenA387000Rows08832_08896 :=
  screenA387000Block08832_08864.append screenA387000Block08864_08896

def screenA387000Rows08896_08960 : List CellEndpoint := screenA387000Rows08896_08928++screenA387000Rows08928_08960
theorem screenA387000Block08896_08960 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08896 screenA387000Boundary08960 screenA387000Rows08896_08960 :=
  screenA387000Block08896_08928.append screenA387000Block08928_08960

def screenA387000Rows08832_08960 : List CellEndpoint := screenA387000Rows08832_08896++screenA387000Rows08896_08960
theorem screenA387000Block08832_08960 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08832 screenA387000Boundary08960 screenA387000Rows08832_08960 :=
  screenA387000Block08832_08896.append screenA387000Block08896_08960

def screenA387000Rows08704_08960 : List CellEndpoint := screenA387000Rows08704_08832++screenA387000Rows08832_08960
theorem screenA387000Block08704_08960 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08704 screenA387000Boundary08960 screenA387000Rows08704_08960 :=
  screenA387000Block08704_08832.append screenA387000Block08832_08960

def screenA387000Rows08960_09024 : List CellEndpoint := screenA387000Rows08960_08992++screenA387000Rows08992_09024
theorem screenA387000Block08960_09024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08960 screenA387000Boundary09024 screenA387000Rows08960_09024 :=
  screenA387000Block08960_08992.append screenA387000Block08992_09024

def screenA387000Rows09024_09088 : List CellEndpoint := screenA387000Rows09024_09056++screenA387000Rows09056_09088
theorem screenA387000Block09024_09088 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09024 screenA387000Boundary09088 screenA387000Rows09024_09088 :=
  screenA387000Block09024_09056.append screenA387000Block09056_09088

def screenA387000Rows08960_09088 : List CellEndpoint := screenA387000Rows08960_09024++screenA387000Rows09024_09088
theorem screenA387000Block08960_09088 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08960 screenA387000Boundary09088 screenA387000Rows08960_09088 :=
  screenA387000Block08960_09024.append screenA387000Block09024_09088

def screenA387000Rows09088_09152 : List CellEndpoint := screenA387000Rows09088_09120++screenA387000Rows09120_09152
theorem screenA387000Block09088_09152 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09088 screenA387000Boundary09152 screenA387000Rows09088_09152 :=
  screenA387000Block09088_09120.append screenA387000Block09120_09152

def screenA387000Rows09152_09216 : List CellEndpoint := screenA387000Rows09152_09184++screenA387000Rows09184_09216
theorem screenA387000Block09152_09216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09152 screenA387000Boundary09216 screenA387000Rows09152_09216 :=
  screenA387000Block09152_09184.append screenA387000Block09184_09216

def screenA387000Rows09088_09216 : List CellEndpoint := screenA387000Rows09088_09152++screenA387000Rows09152_09216
theorem screenA387000Block09088_09216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09088 screenA387000Boundary09216 screenA387000Rows09088_09216 :=
  screenA387000Block09088_09152.append screenA387000Block09152_09216

def screenA387000Rows08960_09216 : List CellEndpoint := screenA387000Rows08960_09088++screenA387000Rows09088_09216
theorem screenA387000Block08960_09216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08960 screenA387000Boundary09216 screenA387000Rows08960_09216 :=
  screenA387000Block08960_09088.append screenA387000Block09088_09216

def screenA387000Rows08704_09216 : List CellEndpoint := screenA387000Rows08704_08960++screenA387000Rows08960_09216
theorem screenA387000Block08704_09216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08704 screenA387000Boundary09216 screenA387000Rows08704_09216 :=
  screenA387000Block08704_08960.append screenA387000Block08960_09216

end V8.RealModel.ScreenGrid
