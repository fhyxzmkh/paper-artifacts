import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows09728_09760 : List CellEndpoint := [
  ⟨3303054,3602324⟩,
  ⟨3302995,3602271⟩,
  ⟨3302936,3602217⟩,
  ⟨3302877,3602164⟩,
  ⟨3302818,3602111⟩,
  ⟨3302759,3602057⟩,
  ⟨3302700,3602004⟩,
  ⟨3302642,3601950⟩,
  ⟨3302583,3601897⟩,
  ⟨3302524,3601844⟩,
  ⟨3302465,3601790⟩,
  ⟨3302406,3601737⟩,
  ⟨3302347,3601683⟩,
  ⟨3302288,3601630⟩,
  ⟨3302229,3601577⟩,
  ⟨3302171,3601523⟩,
  ⟨3302112,3601470⟩,
  ⟨3302053,3601417⟩,
  ⟨3301994,3601363⟩,
  ⟨3301935,3601310⟩,
  ⟨3301876,3601257⟩,
  ⟨3301817,3601203⟩,
  ⟨3301759,3601150⟩,
  ⟨3301700,3601097⟩,
  ⟨3301641,3601043⟩,
  ⟨3301582,3600990⟩,
  ⟨3301523,3600937⟩,
  ⟨3301465,3600883⟩,
  ⟨3301406,3600830⟩,
  ⟨3301347,3600777⟩,
  ⟨3301288,3600723⟩,
  ⟨3301229,3600670⟩
]

theorem screenA109300Block09728_09760 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09728 screenA109300Boundary09760 screenA109300Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9728 screenA109300Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09760_09792 : List CellEndpoint := [
  ⟨3301171,3600617⟩,
  ⟨3301112,3600564⟩,
  ⟨3301053,3600510⟩,
  ⟨3300994,3600457⟩,
  ⟨3300936,3600404⟩,
  ⟨3300877,3600351⟩,
  ⟨3300818,3600297⟩,
  ⟨3300759,3600244⟩,
  ⟨3300701,3600191⟩,
  ⟨3300642,3600138⟩,
  ⟨3300583,3600084⟩,
  ⟨3300525,3600031⟩,
  ⟨3300466,3599978⟩,
  ⟨3300407,3599925⟩,
  ⟨3300348,3599872⟩,
  ⟨3300290,3599818⟩,
  ⟨3300231,3599765⟩,
  ⟨3300172,3599712⟩,
  ⟨3300114,3599659⟩,
  ⟨3300055,3599606⟩,
  ⟨3299996,3599552⟩,
  ⟨3299938,3599499⟩,
  ⟨3299879,3599446⟩,
  ⟨3299820,3599393⟩,
  ⟨3299762,3599340⟩,
  ⟨3299703,3599287⟩,
  ⟨3299644,3599233⟩,
  ⟨3299586,3599180⟩,
  ⟨3299527,3599127⟩,
  ⟨3299468,3599074⟩,
  ⟨3299410,3599021⟩,
  ⟨3299351,3598968⟩
]

theorem screenA109300Block09760_09792 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09760 screenA109300Boundary09792 screenA109300Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9760 screenA109300Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09792_09824 : List CellEndpoint := [
  ⟨3299292,3598915⟩,
  ⟨3299234,3598861⟩,
  ⟨3299175,3598808⟩,
  ⟨3299117,3598755⟩,
  ⟨3299058,3598702⟩,
  ⟨3298999,3598649⟩,
  ⟨3298941,3598596⟩,
  ⟨3298882,3598543⟩,
  ⟨3298824,3598490⟩,
  ⟨3298765,3598437⟩,
  ⟨3298706,3598384⟩,
  ⟨3298648,3598330⟩,
  ⟨3298589,3598277⟩,
  ⟨3298531,3598224⟩,
  ⟨3298472,3598171⟩,
  ⟨3298414,3598118⟩,
  ⟨3298355,3598065⟩,
  ⟨3298297,3598012⟩,
  ⟨3298238,3597959⟩,
  ⟨3298179,3597906⟩,
  ⟨3298121,3597853⟩,
  ⟨3298062,3597800⟩,
  ⟨3298004,3597747⟩,
  ⟨3297945,3597694⟩,
  ⟨3297887,3597641⟩,
  ⟨3297828,3597588⟩,
  ⟨3297770,3597535⟩,
  ⟨3297711,3597482⟩,
  ⟨3297653,3597429⟩,
  ⟨3297594,3597376⟩,
  ⟨3297536,3597323⟩,
  ⟨3297477,3597270⟩
]

theorem screenA109300Block09792_09824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09792 screenA109300Boundary09824 screenA109300Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9792 screenA109300Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09824_09856 : List CellEndpoint := [
  ⟨3297419,3597217⟩,
  ⟨3297360,3597164⟩,
  ⟨3297302,3597111⟩,
  ⟨3297243,3597058⟩,
  ⟨3297185,3597005⟩,
  ⟨3297126,3596952⟩,
  ⟨3297068,3596899⟩,
  ⟨3297010,3596846⟩,
  ⟨3296951,3596793⟩,
  ⟨3296893,3596740⟩,
  ⟨3296834,3596688⟩,
  ⟨3296776,3596635⟩,
  ⟨3296717,3596582⟩,
  ⟨3296659,3596529⟩,
  ⟨3296601,3596476⟩,
  ⟨3296542,3596423⟩,
  ⟨3296484,3596370⟩,
  ⟨3296425,3596317⟩,
  ⟨3296367,3596264⟩,
  ⟨3296309,3596211⟩,
  ⟨3296250,3596159⟩,
  ⟨3296192,3596106⟩,
  ⟨3296133,3596053⟩,
  ⟨3296075,3596000⟩,
  ⟨3296017,3595947⟩,
  ⟨3295958,3595894⟩,
  ⟨3295900,3595841⟩,
  ⟨3295842,3595788⟩,
  ⟨3295783,3595736⟩,
  ⟨3295725,3595683⟩,
  ⟨3295666,3595630⟩,
  ⟨3295608,3595577⟩
]

theorem screenA109300Block09824_09856 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09824 screenA109300Boundary09856 screenA109300Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9824 screenA109300Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09856_09888 : List CellEndpoint := [
  ⟨3295550,3595524⟩,
  ⟨3295491,3595471⟩,
  ⟨3295433,3595419⟩,
  ⟨3295375,3595366⟩,
  ⟨3295317,3595313⟩,
  ⟨3295258,3595260⟩,
  ⟨3295200,3595207⟩,
  ⟨3295142,3595155⟩,
  ⟨3295083,3595102⟩,
  ⟨3295025,3595049⟩,
  ⟨3294967,3594996⟩,
  ⟨3294908,3594944⟩,
  ⟨3294850,3594891⟩,
  ⟨3294792,3594838⟩,
  ⟨3294734,3594785⟩,
  ⟨3294675,3594732⟩,
  ⟨3294617,3594680⟩,
  ⟨3294559,3594627⟩,
  ⟨3294501,3594574⟩,
  ⟨3294442,3594522⟩,
  ⟨3294384,3594469⟩,
  ⟨3294326,3594416⟩,
  ⟨3294268,3594363⟩,
  ⟨3294209,3594311⟩,
  ⟨3294151,3594258⟩,
  ⟨3294093,3594205⟩,
  ⟨3294035,3594152⟩,
  ⟨3293977,3594100⟩,
  ⟨3293918,3594047⟩,
  ⟨3293860,3593994⟩,
  ⟨3293802,3593942⟩,
  ⟨3293744,3593889⟩
]

theorem screenA109300Block09856_09888 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09856 screenA109300Boundary09888 screenA109300Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9856 screenA109300Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09888_09920 : List CellEndpoint := [
  ⟨3293686,3593836⟩,
  ⟨3293628,3593784⟩,
  ⟨3293569,3593731⟩,
  ⟨3293511,3593678⟩,
  ⟨3293453,3593626⟩,
  ⟨3293395,3593573⟩,
  ⟨3293337,3593520⟩,
  ⟨3293279,3593468⟩,
  ⟨3293220,3593415⟩,
  ⟨3293162,3593362⟩,
  ⟨3293104,3593310⟩,
  ⟨3293046,3593257⟩,
  ⟨3292988,3593205⟩,
  ⟨3292930,3593152⟩,
  ⟨3292872,3593099⟩,
  ⟨3292814,3593047⟩,
  ⟨3292755,3592994⟩,
  ⟨3292697,3592942⟩,
  ⟨3292639,3592889⟩,
  ⟨3292581,3592836⟩,
  ⟨3292523,3592784⟩,
  ⟨3292465,3592731⟩,
  ⟨3292407,3592679⟩,
  ⟨3292349,3592626⟩,
  ⟨3292291,3592574⟩,
  ⟨3292233,3592521⟩,
  ⟨3292175,3592468⟩,
  ⟨3292116,3592416⟩,
  ⟨3292058,3592363⟩,
  ⟨3292000,3592311⟩,
  ⟨3291942,3592258⟩,
  ⟨3291884,3592206⟩
]

theorem screenA109300Block09888_09920 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09888 screenA109300Boundary09920 screenA109300Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9888 screenA109300Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09920_09952 : List CellEndpoint := [
  ⟨3291826,3592153⟩,
  ⟨3291768,3592101⟩,
  ⟨3291710,3592048⟩,
  ⟨3291652,3591996⟩,
  ⟨3291594,3591943⟩,
  ⟨3291536,3591891⟩,
  ⟨3291478,3591838⟩,
  ⟨3291420,3591786⟩,
  ⟨3291362,3591733⟩,
  ⟨3291304,3591681⟩,
  ⟨3291246,3591628⟩,
  ⟨3291188,3591576⟩,
  ⟨3291130,3591523⟩,
  ⟨3291072,3591471⟩,
  ⟨3291014,3591418⟩,
  ⟨3290956,3591366⟩,
  ⟨3290898,3591313⟩,
  ⟨3290840,3591261⟩,
  ⟨3290782,3591208⟩,
  ⟨3290724,3591156⟩,
  ⟨3290666,3591104⟩,
  ⟨3290608,3591051⟩,
  ⟨3290551,3590999⟩,
  ⟨3290493,3590946⟩,
  ⟨3290435,3590894⟩,
  ⟨3290377,3590841⟩,
  ⟨3290319,3590789⟩,
  ⟨3290261,3590737⟩,
  ⟨3290203,3590684⟩,
  ⟨3290145,3590632⟩,
  ⟨3290087,3590579⟩,
  ⟨3290029,3590527⟩
]

theorem screenA109300Block09920_09952 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09920 screenA109300Boundary09952 screenA109300Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9920 screenA109300Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09952_09984 : List CellEndpoint := [
  ⟨3289971,3590475⟩,
  ⟨3289913,3590422⟩,
  ⟨3289856,3590370⟩,
  ⟨3289798,3590318⟩,
  ⟨3289740,3590265⟩,
  ⟨3289682,3590213⟩,
  ⟨3289624,3590161⟩,
  ⟨3289566,3590108⟩,
  ⟨3289508,3590056⟩,
  ⟨3289450,3590004⟩,
  ⟨3289393,3589951⟩,
  ⟨3289335,3589899⟩,
  ⟨3289277,3589847⟩,
  ⟨3289219,3589794⟩,
  ⟨3289161,3589742⟩,
  ⟨3289103,3589690⟩,
  ⟨3289046,3589637⟩,
  ⟨3288988,3589585⟩,
  ⟨3288930,3589533⟩,
  ⟨3288872,3589480⟩,
  ⟨3288814,3589428⟩,
  ⟨3288756,3589376⟩,
  ⟨3288699,3589324⟩,
  ⟨3288641,3589271⟩,
  ⟨3288583,3589219⟩,
  ⟨3288525,3589167⟩,
  ⟨3288468,3589114⟩,
  ⟨3288410,3589062⟩,
  ⟨3288352,3589010⟩,
  ⟨3288294,3588958⟩,
  ⟨3288236,3588905⟩,
  ⟨3288179,3588853⟩
]

theorem screenA109300Block09952_09984 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09952 screenA109300Boundary09984 screenA109300Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9952 screenA109300Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09984_10016 : List CellEndpoint := [
  ⟨3288121,3588801⟩,
  ⟨3288063,3588749⟩,
  ⟨3288006,3588697⟩,
  ⟨3287948,3588644⟩,
  ⟨3287890,3588592⟩,
  ⟨3287832,3588540⟩,
  ⟨3287775,3588488⟩,
  ⟨3287717,3588435⟩,
  ⟨3287659,3588383⟩,
  ⟨3287601,3588331⟩,
  ⟨3287544,3588279⟩,
  ⟨3287486,3588227⟩,
  ⟨3287428,3588175⟩,
  ⟨3287371,3588122⟩,
  ⟨3287313,3588070⟩,
  ⟨3287255,3588018⟩,
  ⟨3287198,3587966⟩,
  ⟨3287140,3587914⟩,
  ⟨3287082,3587862⟩,
  ⟨3287025,3587809⟩,
  ⟨3286967,3587757⟩,
  ⟨3286909,3587705⟩,
  ⟨3286852,3587653⟩,
  ⟨3286794,3587601⟩,
  ⟨3286736,3587549⟩,
  ⟨3286679,3587497⟩,
  ⟨3286621,3587444⟩,
  ⟨3286563,3587392⟩,
  ⟨3286506,3587340⟩,
  ⟨3286448,3587288⟩,
  ⟨3286391,3587236⟩,
  ⟨3286333,3587184⟩
]

theorem screenA109300Block09984_10016 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09984 screenA109300Boundary10016 screenA109300Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 9984 screenA109300Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10016_10048 : List CellEndpoint := [
  ⟨3286275,3587132⟩,
  ⟨3286218,3587080⟩,
  ⟨3286160,3587028⟩,
  ⟨3286103,3586976⟩,
  ⟨3286045,3586924⟩,
  ⟨3285987,3586872⟩,
  ⟨3285930,3586819⟩,
  ⟨3285872,3586767⟩,
  ⟨3285815,3586715⟩,
  ⟨3285757,3586663⟩,
  ⟨3285699,3586611⟩,
  ⟨3285642,3586559⟩,
  ⟨3285584,3586507⟩,
  ⟨3285527,3586455⟩,
  ⟨3285469,3586403⟩,
  ⟨3285412,3586351⟩,
  ⟨3285354,3586299⟩,
  ⟨3285297,3586247⟩,
  ⟨3285239,3586195⟩,
  ⟨3285182,3586143⟩,
  ⟨3285124,3586091⟩,
  ⟨3285067,3586039⟩,
  ⟨3285009,3585987⟩,
  ⟨3284952,3585935⟩,
  ⟨3284894,3585883⟩,
  ⟨3284837,3585831⟩,
  ⟨3284779,3585779⟩,
  ⟨3284722,3585727⟩,
  ⟨3284664,3585675⟩,
  ⟨3284607,3585623⟩,
  ⟨3284549,3585571⟩,
  ⟨3284492,3585519⟩
]

theorem screenA109300Block10016_10048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10016 screenA109300Boundary10048 screenA109300Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10016 screenA109300Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10048_10080 : List CellEndpoint := [
  ⟨3284434,3585467⟩,
  ⟨3284377,3585416⟩,
  ⟨3284319,3585364⟩,
  ⟨3284262,3585312⟩,
  ⟨3284204,3585260⟩,
  ⟨3284147,3585208⟩,
  ⟨3284089,3585156⟩,
  ⟨3284032,3585104⟩,
  ⟨3283975,3585052⟩,
  ⟨3283917,3585000⟩,
  ⟨3283860,3584948⟩,
  ⟨3283802,3584896⟩,
  ⟨3283745,3584844⟩,
  ⟨3283688,3584793⟩,
  ⟨3283630,3584741⟩,
  ⟨3283573,3584689⟩,
  ⟨3283515,3584637⟩,
  ⟨3283458,3584585⟩,
  ⟨3283401,3584533⟩,
  ⟨3283343,3584481⟩,
  ⟨3283286,3584430⟩,
  ⟨3283228,3584378⟩,
  ⟨3283171,3584326⟩,
  ⟨3283114,3584274⟩,
  ⟨3283056,3584222⟩,
  ⟨3282999,3584170⟩,
  ⟨3282942,3584118⟩,
  ⟨3282884,3584067⟩,
  ⟨3282827,3584015⟩,
  ⟨3282770,3583963⟩,
  ⟨3282712,3583911⟩,
  ⟨3282655,3583859⟩
]

theorem screenA109300Block10048_10080 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10048 screenA109300Boundary10080 screenA109300Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10048 screenA109300Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10080_10112 : List CellEndpoint := [
  ⟨3282598,3583808⟩,
  ⟨3282540,3583756⟩,
  ⟨3282483,3583704⟩,
  ⟨3282426,3583652⟩,
  ⟨3282368,3583600⟩,
  ⟨3282311,3583549⟩,
  ⟨3282254,3583497⟩,
  ⟨3282197,3583445⟩,
  ⟨3282139,3583393⟩,
  ⟨3282082,3583342⟩,
  ⟨3282025,3583290⟩,
  ⟨3281967,3583238⟩,
  ⟨3281910,3583186⟩,
  ⟨3281853,3583135⟩,
  ⟨3281796,3583083⟩,
  ⟨3281738,3583031⟩,
  ⟨3281681,3582979⟩,
  ⟨3281624,3582928⟩,
  ⟨3281567,3582876⟩,
  ⟨3281509,3582824⟩,
  ⟨3281452,3582773⟩,
  ⟨3281395,3582721⟩,
  ⟨3281338,3582669⟩,
  ⟨3281280,3582617⟩,
  ⟨3281223,3582566⟩,
  ⟨3281166,3582514⟩,
  ⟨3281109,3582462⟩,
  ⟨3281051,3582411⟩,
  ⟨3280994,3582359⟩,
  ⟨3280937,3582307⟩,
  ⟨3280880,3582256⟩,
  ⟨3280823,3582204⟩
]

theorem screenA109300Block10080_10112 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10080 screenA109300Boundary10112 screenA109300Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10080 screenA109300Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10112_10144 : List CellEndpoint := [
  ⟨3280765,3582152⟩,
  ⟨3280708,3582101⟩,
  ⟨3280651,3582049⟩,
  ⟨3280594,3581997⟩,
  ⟨3280537,3581946⟩,
  ⟨3280480,3581894⟩,
  ⟨3280422,3581843⟩,
  ⟨3280365,3581791⟩,
  ⟨3280308,3581739⟩,
  ⟨3280251,3581688⟩,
  ⟨3280194,3581636⟩,
  ⟨3280137,3581584⟩,
  ⟨3280080,3581533⟩,
  ⟨3280022,3581481⟩,
  ⟨3279965,3581430⟩,
  ⟨3279908,3581378⟩,
  ⟨3279851,3581326⟩,
  ⟨3279794,3581275⟩,
  ⟨3279737,3581223⟩,
  ⟨3279680,3581172⟩,
  ⟨3279623,3581120⟩,
  ⟨3279566,3581069⟩,
  ⟨3279508,3581017⟩,
  ⟨3279451,3580965⟩,
  ⟨3279394,3580914⟩,
  ⟨3279337,3580862⟩,
  ⟨3279280,3580811⟩,
  ⟨3279223,3580759⟩,
  ⟨3279166,3580708⟩,
  ⟨3279109,3580656⟩,
  ⟨3279052,3580605⟩,
  ⟨3278995,3580553⟩
]

theorem screenA109300Block10112_10144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10112 screenA109300Boundary10144 screenA109300Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10112 screenA109300Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10144_10176 : List CellEndpoint := [
  ⟨3278938,3580502⟩,
  ⟨3278881,3580450⟩,
  ⟨3278824,3580399⟩,
  ⟨3278767,3580347⟩,
  ⟨3278710,3580296⟩,
  ⟨3278653,3580244⟩,
  ⟨3278596,3580193⟩,
  ⟨3278539,3580141⟩,
  ⟨3278482,3580090⟩,
  ⟨3278425,3580038⟩,
  ⟨3278368,3579987⟩,
  ⟨3278311,3579935⟩,
  ⟨3278254,3579884⟩,
  ⟨3278197,3579832⟩,
  ⟨3278140,3579781⟩,
  ⟨3278083,3579729⟩,
  ⟨3278026,3579678⟩,
  ⟨3277969,3579627⟩,
  ⟨3277912,3579575⟩,
  ⟨3277855,3579524⟩,
  ⟨3277798,3579472⟩,
  ⟨3277741,3579421⟩,
  ⟨3277684,3579369⟩,
  ⟨3277627,3579318⟩,
  ⟨3277570,3579267⟩,
  ⟨3277513,3579215⟩,
  ⟨3277456,3579164⟩,
  ⟨3277399,3579112⟩,
  ⟨3277342,3579061⟩,
  ⟨3277285,3579010⟩,
  ⟨3277228,3578958⟩,
  ⟨3277172,3578907⟩
]

theorem screenA109300Block10144_10176 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10144 screenA109300Boundary10176 screenA109300Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10144 screenA109300Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10176_10208 : List CellEndpoint := [
  ⟨3277115,3578856⟩,
  ⟨3277058,3578804⟩,
  ⟨3277001,3578753⟩,
  ⟨3276944,3578701⟩,
  ⟨3276887,3578650⟩,
  ⟨3276830,3578599⟩,
  ⟨3276773,3578547⟩,
  ⟨3276716,3578496⟩,
  ⟨3276660,3578445⟩,
  ⟨3276603,3578393⟩,
  ⟨3276546,3578342⟩,
  ⟨3276489,3578291⟩,
  ⟨3276432,3578239⟩,
  ⟨3276375,3578188⟩,
  ⟨3276318,3578137⟩,
  ⟨3276262,3578085⟩,
  ⟨3276205,3578034⟩,
  ⟨3276148,3577983⟩,
  ⟨3276091,3577932⟩,
  ⟨3276034,3577880⟩,
  ⟨3275977,3577829⟩,
  ⟨3275921,3577778⟩,
  ⟨3275864,3577726⟩,
  ⟨3275807,3577675⟩,
  ⟨3275750,3577624⟩,
  ⟨3275693,3577573⟩,
  ⟨3275637,3577521⟩,
  ⟨3275580,3577470⟩,
  ⟨3275523,3577419⟩,
  ⟨3275466,3577368⟩,
  ⟨3275409,3577316⟩,
  ⟨3275353,3577265⟩
]

theorem screenA109300Block10176_10208 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10176 screenA109300Boundary10208 screenA109300Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10176 screenA109300Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10208_10240 : List CellEndpoint := [
  ⟨3275296,3577214⟩,
  ⟨3275239,3577163⟩,
  ⟨3275182,3577111⟩,
  ⟨3275126,3577060⟩,
  ⟨3275069,3577009⟩,
  ⟨3275012,3576958⟩,
  ⟨3274955,3576907⟩,
  ⟨3274898,3576855⟩,
  ⟨3274842,3576804⟩,
  ⟨3274785,3576753⟩,
  ⟨3274728,3576702⟩,
  ⟨3274672,3576651⟩,
  ⟨3274615,3576599⟩,
  ⟨3274558,3576548⟩,
  ⟨3274501,3576497⟩,
  ⟨3274445,3576446⟩,
  ⟨3274388,3576395⟩,
  ⟨3274331,3576344⟩,
  ⟨3274275,3576292⟩,
  ⟨3274218,3576241⟩,
  ⟨3274161,3576190⟩,
  ⟨3274104,3576139⟩,
  ⟨3274048,3576088⟩,
  ⟨3273991,3576037⟩,
  ⟨3273934,3575986⟩,
  ⟨3273878,3575934⟩,
  ⟨3273821,3575883⟩,
  ⟨3273764,3575832⟩,
  ⟨3273708,3575781⟩,
  ⟨3273651,3575730⟩,
  ⟨3273595,3575679⟩,
  ⟨3273538,3575628⟩
]

theorem screenA109300Block10208_10240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10208 screenA109300Boundary10240 screenA109300Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10208 screenA109300Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows09728_09792 : List CellEndpoint := screenA109300Rows09728_09760++screenA109300Rows09760_09792
theorem screenA109300Block09728_09792 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09728 screenA109300Boundary09792 screenA109300Rows09728_09792 :=
  screenA109300Block09728_09760.append screenA109300Block09760_09792

def screenA109300Rows09792_09856 : List CellEndpoint := screenA109300Rows09792_09824++screenA109300Rows09824_09856
theorem screenA109300Block09792_09856 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09792 screenA109300Boundary09856 screenA109300Rows09792_09856 :=
  screenA109300Block09792_09824.append screenA109300Block09824_09856

def screenA109300Rows09728_09856 : List CellEndpoint := screenA109300Rows09728_09792++screenA109300Rows09792_09856
theorem screenA109300Block09728_09856 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09728 screenA109300Boundary09856 screenA109300Rows09728_09856 :=
  screenA109300Block09728_09792.append screenA109300Block09792_09856

def screenA109300Rows09856_09920 : List CellEndpoint := screenA109300Rows09856_09888++screenA109300Rows09888_09920
theorem screenA109300Block09856_09920 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09856 screenA109300Boundary09920 screenA109300Rows09856_09920 :=
  screenA109300Block09856_09888.append screenA109300Block09888_09920

def screenA109300Rows09920_09984 : List CellEndpoint := screenA109300Rows09920_09952++screenA109300Rows09952_09984
theorem screenA109300Block09920_09984 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09920 screenA109300Boundary09984 screenA109300Rows09920_09984 :=
  screenA109300Block09920_09952.append screenA109300Block09952_09984

def screenA109300Rows09856_09984 : List CellEndpoint := screenA109300Rows09856_09920++screenA109300Rows09920_09984
theorem screenA109300Block09856_09984 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09856 screenA109300Boundary09984 screenA109300Rows09856_09984 :=
  screenA109300Block09856_09920.append screenA109300Block09920_09984

def screenA109300Rows09728_09984 : List CellEndpoint := screenA109300Rows09728_09856++screenA109300Rows09856_09984
theorem screenA109300Block09728_09984 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09728 screenA109300Boundary09984 screenA109300Rows09728_09984 :=
  screenA109300Block09728_09856.append screenA109300Block09856_09984

def screenA109300Rows09984_10048 : List CellEndpoint := screenA109300Rows09984_10016++screenA109300Rows10016_10048
theorem screenA109300Block09984_10048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09984 screenA109300Boundary10048 screenA109300Rows09984_10048 :=
  screenA109300Block09984_10016.append screenA109300Block10016_10048

def screenA109300Rows10048_10112 : List CellEndpoint := screenA109300Rows10048_10080++screenA109300Rows10080_10112
theorem screenA109300Block10048_10112 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10048 screenA109300Boundary10112 screenA109300Rows10048_10112 :=
  screenA109300Block10048_10080.append screenA109300Block10080_10112

def screenA109300Rows09984_10112 : List CellEndpoint := screenA109300Rows09984_10048++screenA109300Rows10048_10112
theorem screenA109300Block09984_10112 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09984 screenA109300Boundary10112 screenA109300Rows09984_10112 :=
  screenA109300Block09984_10048.append screenA109300Block10048_10112

def screenA109300Rows10112_10176 : List CellEndpoint := screenA109300Rows10112_10144++screenA109300Rows10144_10176
theorem screenA109300Block10112_10176 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10112 screenA109300Boundary10176 screenA109300Rows10112_10176 :=
  screenA109300Block10112_10144.append screenA109300Block10144_10176

def screenA109300Rows10176_10240 : List CellEndpoint := screenA109300Rows10176_10208++screenA109300Rows10208_10240
theorem screenA109300Block10176_10240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10176 screenA109300Boundary10240 screenA109300Rows10176_10240 :=
  screenA109300Block10176_10208.append screenA109300Block10208_10240

def screenA109300Rows10112_10240 : List CellEndpoint := screenA109300Rows10112_10176++screenA109300Rows10176_10240
theorem screenA109300Block10112_10240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10112 screenA109300Boundary10240 screenA109300Rows10112_10240 :=
  screenA109300Block10112_10176.append screenA109300Block10176_10240

def screenA109300Rows09984_10240 : List CellEndpoint := screenA109300Rows09984_10112++screenA109300Rows10112_10240
theorem screenA109300Block09984_10240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09984 screenA109300Boundary10240 screenA109300Rows09984_10240 :=
  screenA109300Block09984_10112.append screenA109300Block10112_10240

def screenA109300Rows09728_10240 : List CellEndpoint := screenA109300Rows09728_09984++screenA109300Rows09984_10240
theorem screenA109300Block09728_10240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09728 screenA109300Boundary10240 screenA109300Rows09728_10240 :=
  screenA109300Block09728_09984.append screenA109300Block09984_10240

end V8.RealModel.ScreenGrid
