import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows05632_05664 : List CellEndpoint := [
  ⟨3584013,3861560⟩,
  ⟨3583920,3861473⟩,
  ⟨3583827,3861387⟩,
  ⟨3583735,3861300⟩,
  ⟨3583642,3861213⟩,
  ⟨3583549,3861127⟩,
  ⟨3583456,3861040⟩,
  ⟨3583363,3860953⟩,
  ⟨3583271,3860867⟩,
  ⟨3583178,3860780⟩,
  ⟨3583085,3860693⟩,
  ⟨3582992,3860607⟩,
  ⟨3582900,3860520⟩,
  ⟨3582807,3860434⟩,
  ⟨3582714,3860347⟩,
  ⟨3582622,3860261⟩,
  ⟨3582529,3860174⟩,
  ⟨3582436,3860087⟩,
  ⟨3582344,3860001⟩,
  ⟨3582251,3859914⟩,
  ⟨3582158,3859828⟩,
  ⟨3582066,3859742⟩,
  ⟨3581973,3859655⟩,
  ⟨3581881,3859569⟩,
  ⟨3581788,3859482⟩,
  ⟨3581695,3859396⟩,
  ⟨3581603,3859309⟩,
  ⟨3581510,3859223⟩,
  ⟨3581418,3859137⟩,
  ⟨3581325,3859050⟩,
  ⟨3581233,3858964⟩,
  ⟨3581140,3858878⟩
]

theorem screenA102700Block05632_05664 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05632 screenA102700Boundary05664 screenA102700Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5632 screenA102700Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05664_05696 : List CellEndpoint := [
  ⟨3581048,3858791⟩,
  ⟨3580956,3858705⟩,
  ⟨3580863,3858619⟩,
  ⟨3580771,3858532⟩,
  ⟨3580678,3858446⟩,
  ⟨3580586,3858360⟩,
  ⟨3580494,3858274⟩,
  ⟨3580401,3858187⟩,
  ⟨3580309,3858101⟩,
  ⟨3580217,3858015⟩,
  ⟨3580124,3857929⟩,
  ⟨3580032,3857843⟩,
  ⟨3579940,3857757⟩,
  ⟨3579847,3857670⟩,
  ⟨3579755,3857584⟩,
  ⟨3579663,3857498⟩,
  ⟨3579571,3857412⟩,
  ⟨3579478,3857326⟩,
  ⟨3579386,3857240⟩,
  ⟨3579294,3857154⟩,
  ⟨3579202,3857068⟩,
  ⟨3579110,3856982⟩,
  ⟨3579018,3856896⟩,
  ⟨3578926,3856810⟩,
  ⟨3578833,3856724⟩,
  ⟨3578741,3856638⟩,
  ⟨3578649,3856552⟩,
  ⟨3578557,3856466⟩,
  ⟨3578465,3856380⟩,
  ⟨3578373,3856294⟩,
  ⟨3578281,3856208⟩,
  ⟨3578189,3856122⟩
]

theorem screenA102700Block05664_05696 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05664 screenA102700Boundary05696 screenA102700Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5664 screenA102700Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05696_05728 : List CellEndpoint := [
  ⟨3578097,3856036⟩,
  ⟨3578005,3855950⟩,
  ⟨3577913,3855865⟩,
  ⟨3577821,3855779⟩,
  ⟨3577729,3855693⟩,
  ⟨3577637,3855607⟩,
  ⟨3577545,3855521⟩,
  ⟨3577453,3855435⟩,
  ⟨3577361,3855350⟩,
  ⟨3577270,3855264⟩,
  ⟨3577178,3855178⟩,
  ⟨3577086,3855092⟩,
  ⟨3576994,3855007⟩,
  ⟨3576902,3854921⟩,
  ⟨3576810,3854835⟩,
  ⟨3576719,3854750⟩,
  ⟨3576627,3854664⟩,
  ⟨3576535,3854578⟩,
  ⟨3576443,3854493⟩,
  ⟨3576352,3854407⟩,
  ⟨3576260,3854321⟩,
  ⟨3576168,3854236⟩,
  ⟨3576077,3854150⟩,
  ⟨3575985,3854065⟩,
  ⟨3575893,3853979⟩,
  ⟨3575802,3853893⟩,
  ⟨3575710,3853808⟩,
  ⟨3575618,3853722⟩,
  ⟨3575527,3853637⟩,
  ⟨3575435,3853551⟩,
  ⟨3575343,3853466⟩,
  ⟨3575252,3853380⟩
]

theorem screenA102700Block05696_05728 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05696 screenA102700Boundary05728 screenA102700Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5696 screenA102700Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05728_05760 : List CellEndpoint := [
  ⟨3575160,3853295⟩,
  ⟨3575069,3853209⟩,
  ⟨3574977,3853124⟩,
  ⟨3574886,3853039⟩,
  ⟨3574794,3852953⟩,
  ⟨3574703,3852868⟩,
  ⟨3574611,3852782⟩,
  ⟨3574520,3852697⟩,
  ⟨3574428,3852612⟩,
  ⟨3574337,3852526⟩,
  ⟨3574245,3852441⟩,
  ⟨3574154,3852356⟩,
  ⟨3574063,3852270⟩,
  ⟨3573971,3852185⟩,
  ⟨3573880,3852100⟩,
  ⟨3573789,3852015⟩,
  ⟨3573697,3851929⟩,
  ⟨3573606,3851844⟩,
  ⟨3573515,3851759⟩,
  ⟨3573423,3851674⟩,
  ⟨3573332,3851588⟩,
  ⟨3573241,3851503⟩,
  ⟨3573149,3851418⟩,
  ⟨3573058,3851333⟩,
  ⟨3572967,3851248⟩,
  ⟨3572876,3851163⟩,
  ⟨3572785,3851078⟩,
  ⟨3572693,3850992⟩,
  ⟨3572602,3850907⟩,
  ⟨3572511,3850822⟩,
  ⟨3572420,3850737⟩,
  ⟨3572329,3850652⟩
]

theorem screenA102700Block05728_05760 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05728 screenA102700Boundary05760 screenA102700Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5728 screenA102700Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05760_05792 : List CellEndpoint := [
  ⟨3572238,3850567⟩,
  ⟨3572146,3850482⟩,
  ⟨3572055,3850397⟩,
  ⟨3571964,3850312⟩,
  ⟨3571873,3850227⟩,
  ⟨3571782,3850142⟩,
  ⟨3571691,3850057⟩,
  ⟨3571600,3849972⟩,
  ⟨3571509,3849887⟩,
  ⟨3571418,3849802⟩,
  ⟨3571327,3849717⟩,
  ⟨3571236,3849633⟩,
  ⟨3571145,3849548⟩,
  ⟨3571054,3849463⟩,
  ⟨3570963,3849378⟩,
  ⟨3570872,3849293⟩,
  ⟨3570781,3849208⟩,
  ⟨3570690,3849123⟩,
  ⟨3570600,3849039⟩,
  ⟨3570509,3848954⟩,
  ⟨3570418,3848869⟩,
  ⟨3570327,3848784⟩,
  ⟨3570236,3848700⟩,
  ⟨3570145,3848615⟩,
  ⟨3570055,3848530⟩,
  ⟨3569964,3848445⟩,
  ⟨3569873,3848361⟩,
  ⟨3569782,3848276⟩,
  ⟨3569692,3848191⟩,
  ⟨3569601,3848107⟩,
  ⟨3569510,3848022⟩,
  ⟨3569419,3847937⟩
]

theorem screenA102700Block05760_05792 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05760 screenA102700Boundary05792 screenA102700Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5760 screenA102700Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05792_05824 : List CellEndpoint := [
  ⟨3569329,3847853⟩,
  ⟨3569238,3847768⟩,
  ⟨3569147,3847684⟩,
  ⟨3569057,3847599⟩,
  ⟨3568966,3847514⟩,
  ⟨3568875,3847430⟩,
  ⟨3568785,3847345⟩,
  ⟨3568694,3847261⟩,
  ⟨3568604,3847176⟩,
  ⟨3568513,3847092⟩,
  ⟨3568422,3847007⟩,
  ⟨3568332,3846923⟩,
  ⟨3568241,3846838⟩,
  ⟨3568151,3846754⟩,
  ⟨3568060,3846669⟩,
  ⟨3567970,3846585⟩,
  ⟨3567879,3846501⟩,
  ⟨3567789,3846416⟩,
  ⟨3567699,3846332⟩,
  ⟨3567608,3846247⟩,
  ⟨3567518,3846163⟩,
  ⟨3567427,3846079⟩,
  ⟨3567337,3845994⟩,
  ⟨3567246,3845910⟩,
  ⟨3567156,3845826⟩,
  ⟨3567066,3845741⟩,
  ⟨3566975,3845657⟩,
  ⟨3566885,3845573⟩,
  ⟨3566795,3845489⟩,
  ⟨3566704,3845404⟩,
  ⟨3566614,3845320⟩,
  ⟨3566524,3845236⟩
]

theorem screenA102700Block05792_05824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05792 screenA102700Boundary05824 screenA102700Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5792 screenA102700Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05824_05856 : List CellEndpoint := [
  ⟨3566434,3845152⟩,
  ⟨3566343,3845067⟩,
  ⟨3566253,3844983⟩,
  ⟨3566163,3844899⟩,
  ⟨3566073,3844815⟩,
  ⟨3565982,3844731⟩,
  ⟨3565892,3844647⟩,
  ⟨3565802,3844562⟩,
  ⟨3565712,3844478⟩,
  ⟨3565622,3844394⟩,
  ⟨3565532,3844310⟩,
  ⟨3565441,3844226⟩,
  ⟨3565351,3844142⟩,
  ⟨3565261,3844058⟩,
  ⟨3565171,3843974⟩,
  ⟨3565081,3843890⟩,
  ⟨3564991,3843806⟩,
  ⟨3564901,3843722⟩,
  ⟨3564811,3843638⟩,
  ⟨3564721,3843554⟩,
  ⟨3564631,3843470⟩,
  ⟨3564541,3843386⟩,
  ⟨3564451,3843302⟩,
  ⟨3564361,3843218⟩,
  ⟨3564271,3843134⟩,
  ⟨3564181,3843050⟩,
  ⟨3564091,3842967⟩,
  ⟨3564001,3842883⟩,
  ⟨3563911,3842799⟩,
  ⟨3563822,3842715⟩,
  ⟨3563732,3842631⟩,
  ⟨3563642,3842547⟩
]

theorem screenA102700Block05824_05856 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05824 screenA102700Boundary05856 screenA102700Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5824 screenA102700Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05856_05888 : List CellEndpoint := [
  ⟨3563552,3842464⟩,
  ⟨3563462,3842380⟩,
  ⟨3563372,3842296⟩,
  ⟨3563282,3842212⟩,
  ⟨3563193,3842128⟩,
  ⟨3563103,3842045⟩,
  ⟨3563013,3841961⟩,
  ⟨3562923,3841877⟩,
  ⟨3562834,3841794⟩,
  ⟨3562744,3841710⟩,
  ⟨3562654,3841626⟩,
  ⟨3562565,3841543⟩,
  ⟨3562475,3841459⟩,
  ⟨3562385,3841375⟩,
  ⟨3562296,3841292⟩,
  ⟨3562206,3841208⟩,
  ⟨3562116,3841124⟩,
  ⟨3562027,3841041⟩,
  ⟨3561937,3840957⟩,
  ⟨3561847,3840874⟩,
  ⟨3561758,3840790⟩,
  ⟨3561668,3840707⟩,
  ⟨3561579,3840623⟩,
  ⟨3561489,3840540⟩,
  ⟨3561400,3840456⟩,
  ⟨3561310,3840373⟩,
  ⟨3561221,3840289⟩,
  ⟨3561131,3840206⟩,
  ⟨3561042,3840122⟩,
  ⟨3560952,3840039⟩,
  ⟨3560863,3839955⟩,
  ⟨3560773,3839872⟩
]

theorem screenA102700Block05856_05888 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05856 screenA102700Boundary05888 screenA102700Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5856 screenA102700Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05888_05920 : List CellEndpoint := [
  ⟨3560684,3839788⟩,
  ⟨3560594,3839705⟩,
  ⟨3560505,3839622⟩,
  ⟨3560416,3839538⟩,
  ⟨3560326,3839455⟩,
  ⟨3560237,3839372⟩,
  ⟨3560148,3839288⟩,
  ⟨3560058,3839205⟩,
  ⟨3559969,3839122⟩,
  ⟨3559880,3839038⟩,
  ⟨3559790,3838955⟩,
  ⟨3559701,3838872⟩,
  ⟨3559612,3838789⟩,
  ⟨3559522,3838705⟩,
  ⟨3559433,3838622⟩,
  ⟨3559344,3838539⟩,
  ⟨3559255,3838456⟩,
  ⟨3559166,3838373⟩,
  ⟨3559076,3838289⟩,
  ⟨3558987,3838206⟩,
  ⟨3558898,3838123⟩,
  ⟨3558809,3838040⟩,
  ⟨3558720,3837957⟩,
  ⟨3558631,3837874⟩,
  ⟨3558541,3837791⟩,
  ⟨3558452,3837708⟩,
  ⟨3558363,3837624⟩,
  ⟨3558274,3837541⟩,
  ⟨3558185,3837458⟩,
  ⟨3558096,3837375⟩,
  ⟨3558007,3837292⟩,
  ⟨3557918,3837209⟩
]

theorem screenA102700Block05888_05920 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05888 screenA102700Boundary05920 screenA102700Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5888 screenA102700Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05920_05952 : List CellEndpoint := [
  ⟨3557829,3837126⟩,
  ⟨3557740,3837043⟩,
  ⟨3557651,3836960⟩,
  ⟨3557562,3836877⟩,
  ⟨3557473,3836794⟩,
  ⟨3557384,3836711⟩,
  ⟨3557295,3836629⟩,
  ⟨3557206,3836546⟩,
  ⟨3557117,3836463⟩,
  ⟨3557028,3836380⟩,
  ⟨3556939,3836297⟩,
  ⟨3556851,3836214⟩,
  ⟨3556762,3836131⟩,
  ⟨3556673,3836048⟩,
  ⟨3556584,3835966⟩,
  ⟨3556495,3835883⟩,
  ⟨3556406,3835800⟩,
  ⟨3556318,3835717⟩,
  ⟨3556229,3835634⟩,
  ⟨3556140,3835552⟩,
  ⟨3556051,3835469⟩,
  ⟨3555962,3835386⟩,
  ⟨3555874,3835303⟩,
  ⟨3555785,3835221⟩,
  ⟨3555696,3835138⟩,
  ⟨3555608,3835055⟩,
  ⟨3555519,3834973⟩,
  ⟨3555430,3834890⟩,
  ⟨3555342,3834807⟩,
  ⟨3555253,3834725⟩,
  ⟨3555164,3834642⟩,
  ⟨3555076,3834559⟩
]

theorem screenA102700Block05920_05952 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05920 screenA102700Boundary05952 screenA102700Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5920 screenA102700Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05952_05984 : List CellEndpoint := [
  ⟨3554987,3834477⟩,
  ⟨3554899,3834394⟩,
  ⟨3554810,3834312⟩,
  ⟨3554721,3834229⟩,
  ⟨3554633,3834146⟩,
  ⟨3554544,3834064⟩,
  ⟨3554456,3833981⟩,
  ⟨3554367,3833899⟩,
  ⟨3554279,3833816⟩,
  ⟨3554190,3833734⟩,
  ⟨3554102,3833651⟩,
  ⟨3554013,3833569⟩,
  ⟨3553925,3833486⟩,
  ⟨3553836,3833404⟩,
  ⟨3553748,3833322⟩,
  ⟨3553660,3833239⟩,
  ⟨3553571,3833157⟩,
  ⟨3553483,3833074⟩,
  ⟨3553394,3832992⟩,
  ⟨3553306,3832910⟩,
  ⟨3553218,3832827⟩,
  ⟨3553129,3832745⟩,
  ⟨3553041,3832663⟩,
  ⟨3552953,3832580⟩,
  ⟨3552864,3832498⟩,
  ⟨3552776,3832416⟩,
  ⟨3552688,3832333⟩,
  ⟨3552600,3832251⟩,
  ⟨3552511,3832169⟩,
  ⟨3552423,3832087⟩,
  ⟨3552335,3832004⟩,
  ⟨3552247,3831922⟩
]

theorem screenA102700Block05952_05984 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05952 screenA102700Boundary05984 screenA102700Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5952 screenA102700Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05984_06016 : List CellEndpoint := [
  ⟨3552158,3831840⟩,
  ⟨3552070,3831758⟩,
  ⟨3551982,3831675⟩,
  ⟨3551894,3831593⟩,
  ⟨3551806,3831511⟩,
  ⟨3551718,3831429⟩,
  ⟨3551630,3831347⟩,
  ⟨3551541,3831265⟩,
  ⟨3551453,3831183⟩,
  ⟨3551365,3831100⟩,
  ⟨3551277,3831018⟩,
  ⟨3551189,3830936⟩,
  ⟨3551101,3830854⟩,
  ⟨3551013,3830772⟩,
  ⟨3550925,3830690⟩,
  ⟨3550837,3830608⟩,
  ⟨3550749,3830526⟩,
  ⟨3550661,3830444⟩,
  ⟨3550573,3830362⟩,
  ⟨3550485,3830280⟩,
  ⟨3550397,3830198⟩,
  ⟨3550309,3830116⟩,
  ⟨3550221,3830034⟩,
  ⟨3550133,3829952⟩,
  ⟨3550045,3829870⟩,
  ⟨3549957,3829788⟩,
  ⟨3549870,3829707⟩,
  ⟨3549782,3829625⟩,
  ⟨3549694,3829543⟩,
  ⟨3549606,3829461⟩,
  ⟨3549518,3829379⟩,
  ⟨3549430,3829297⟩
]

theorem screenA102700Block05984_06016 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05984 screenA102700Boundary06016 screenA102700Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5984 screenA102700Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06016_06048 : List CellEndpoint := [
  ⟨3549343,3829215⟩,
  ⟨3549255,3829134⟩,
  ⟨3549167,3829052⟩,
  ⟨3549079,3828970⟩,
  ⟨3548991,3828888⟩,
  ⟨3548904,3828806⟩,
  ⟨3548816,3828725⟩,
  ⟨3548728,3828643⟩,
  ⟨3548640,3828561⟩,
  ⟨3548553,3828479⟩,
  ⟨3548465,3828398⟩,
  ⟨3548377,3828316⟩,
  ⟨3548290,3828234⟩,
  ⟨3548202,3828153⟩,
  ⟨3548115,3828071⟩,
  ⟨3548027,3827989⟩,
  ⟨3547939,3827908⟩,
  ⟨3547852,3827826⟩,
  ⟨3547764,3827745⟩,
  ⟨3547677,3827663⟩,
  ⟨3547589,3827581⟩,
  ⟨3547501,3827500⟩,
  ⟨3547414,3827418⟩,
  ⟨3547326,3827337⟩,
  ⟨3547239,3827255⟩,
  ⟨3547151,3827174⟩,
  ⟨3547064,3827092⟩,
  ⟨3546976,3827011⟩,
  ⟨3546889,3826929⟩,
  ⟨3546802,3826848⟩,
  ⟨3546714,3826766⟩,
  ⟨3546627,3826685⟩
]

theorem screenA102700Block06016_06048 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06016 screenA102700Boundary06048 screenA102700Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6016 screenA102700Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06048_06080 : List CellEndpoint := [
  ⟨3546539,3826603⟩,
  ⟨3546452,3826522⟩,
  ⟨3546364,3826440⟩,
  ⟨3546277,3826359⟩,
  ⟨3546190,3826278⟩,
  ⟨3546102,3826196⟩,
  ⟨3546015,3826115⟩,
  ⟨3545928,3826033⟩,
  ⟨3545840,3825952⟩,
  ⟨3545753,3825871⟩,
  ⟨3545666,3825789⟩,
  ⟨3545579,3825708⟩,
  ⟨3545491,3825627⟩,
  ⟨3545404,3825546⟩,
  ⟨3545317,3825464⟩,
  ⟨3545230,3825383⟩,
  ⟨3545142,3825302⟩,
  ⟨3545055,3825220⟩,
  ⟨3544968,3825139⟩,
  ⟨3544881,3825058⟩,
  ⟨3544794,3824977⟩,
  ⟨3544707,3824896⟩,
  ⟨3544619,3824814⟩,
  ⟨3544532,3824733⟩,
  ⟨3544445,3824652⟩,
  ⟨3544358,3824571⟩,
  ⟨3544271,3824490⟩,
  ⟨3544184,3824409⟩,
  ⟨3544097,3824328⟩,
  ⟨3544010,3824246⟩,
  ⟨3543923,3824165⟩,
  ⟨3543836,3824084⟩
]

theorem screenA102700Block06048_06080 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06048 screenA102700Boundary06080 screenA102700Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6048 screenA102700Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06080_06112 : List CellEndpoint := [
  ⟨3543749,3824003⟩,
  ⟨3543662,3823922⟩,
  ⟨3543575,3823841⟩,
  ⟨3543488,3823760⟩,
  ⟨3543401,3823679⟩,
  ⟨3543314,3823598⟩,
  ⟨3543227,3823517⟩,
  ⟨3543140,3823436⟩,
  ⟨3543053,3823355⟩,
  ⟨3542966,3823274⟩,
  ⟨3542879,3823193⟩,
  ⟨3542792,3823112⟩,
  ⟨3542706,3823031⟩,
  ⟨3542619,3822950⟩,
  ⟨3542532,3822870⟩,
  ⟨3542445,3822789⟩,
  ⟨3542358,3822708⟩,
  ⟨3542271,3822627⟩,
  ⟨3542185,3822546⟩,
  ⟨3542098,3822465⟩,
  ⟨3542011,3822384⟩,
  ⟨3541924,3822304⟩,
  ⟨3541838,3822223⟩,
  ⟨3541751,3822142⟩,
  ⟨3541664,3822061⟩,
  ⟨3541577,3821980⟩,
  ⟨3541491,3821900⟩,
  ⟨3541404,3821819⟩,
  ⟨3541317,3821738⟩,
  ⟨3541231,3821657⟩,
  ⟨3541144,3821577⟩,
  ⟨3541057,3821496⟩
]

theorem screenA102700Block06080_06112 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06080 screenA102700Boundary06112 screenA102700Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6080 screenA102700Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06112_06144 : List CellEndpoint := [
  ⟨3540971,3821415⟩,
  ⟨3540884,3821335⟩,
  ⟨3540797,3821254⟩,
  ⟨3540711,3821173⟩,
  ⟨3540624,3821093⟩,
  ⟨3540538,3821012⟩,
  ⟨3540451,3820931⟩,
  ⟨3540365,3820851⟩,
  ⟨3540278,3820770⟩,
  ⟨3540191,3820690⟩,
  ⟨3540105,3820609⟩,
  ⟨3540018,3820529⟩,
  ⟨3539932,3820448⟩,
  ⟨3539845,3820367⟩,
  ⟨3539759,3820287⟩,
  ⟨3539673,3820206⟩,
  ⟨3539586,3820126⟩,
  ⟨3539500,3820045⟩,
  ⟨3539413,3819965⟩,
  ⟨3539327,3819884⟩,
  ⟨3539241,3819804⟩,
  ⟨3539154,3819724⟩,
  ⟨3539068,3819643⟩,
  ⟨3538981,3819563⟩,
  ⟨3538895,3819482⟩,
  ⟨3538809,3819402⟩,
  ⟨3538722,3819322⟩,
  ⟨3538636,3819241⟩,
  ⟨3538550,3819161⟩,
  ⟨3538464,3819080⟩,
  ⟨3538377,3819000⟩,
  ⟨3538291,3818920⟩
]

theorem screenA102700Block06112_06144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06112 screenA102700Boundary06144 screenA102700Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6112 screenA102700Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05632_05696 : List CellEndpoint := screenA102700Rows05632_05664++screenA102700Rows05664_05696
theorem screenA102700Block05632_05696 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05632 screenA102700Boundary05696 screenA102700Rows05632_05696 :=
  screenA102700Block05632_05664.append screenA102700Block05664_05696

def screenA102700Rows05696_05760 : List CellEndpoint := screenA102700Rows05696_05728++screenA102700Rows05728_05760
theorem screenA102700Block05696_05760 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05696 screenA102700Boundary05760 screenA102700Rows05696_05760 :=
  screenA102700Block05696_05728.append screenA102700Block05728_05760

def screenA102700Rows05632_05760 : List CellEndpoint := screenA102700Rows05632_05696++screenA102700Rows05696_05760
theorem screenA102700Block05632_05760 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05632 screenA102700Boundary05760 screenA102700Rows05632_05760 :=
  screenA102700Block05632_05696.append screenA102700Block05696_05760

def screenA102700Rows05760_05824 : List CellEndpoint := screenA102700Rows05760_05792++screenA102700Rows05792_05824
theorem screenA102700Block05760_05824 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05760 screenA102700Boundary05824 screenA102700Rows05760_05824 :=
  screenA102700Block05760_05792.append screenA102700Block05792_05824

def screenA102700Rows05824_05888 : List CellEndpoint := screenA102700Rows05824_05856++screenA102700Rows05856_05888
theorem screenA102700Block05824_05888 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05824 screenA102700Boundary05888 screenA102700Rows05824_05888 :=
  screenA102700Block05824_05856.append screenA102700Block05856_05888

def screenA102700Rows05760_05888 : List CellEndpoint := screenA102700Rows05760_05824++screenA102700Rows05824_05888
theorem screenA102700Block05760_05888 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05760 screenA102700Boundary05888 screenA102700Rows05760_05888 :=
  screenA102700Block05760_05824.append screenA102700Block05824_05888

def screenA102700Rows05632_05888 : List CellEndpoint := screenA102700Rows05632_05760++screenA102700Rows05760_05888
theorem screenA102700Block05632_05888 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05632 screenA102700Boundary05888 screenA102700Rows05632_05888 :=
  screenA102700Block05632_05760.append screenA102700Block05760_05888

def screenA102700Rows05888_05952 : List CellEndpoint := screenA102700Rows05888_05920++screenA102700Rows05920_05952
theorem screenA102700Block05888_05952 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05888 screenA102700Boundary05952 screenA102700Rows05888_05952 :=
  screenA102700Block05888_05920.append screenA102700Block05920_05952

def screenA102700Rows05952_06016 : List CellEndpoint := screenA102700Rows05952_05984++screenA102700Rows05984_06016
theorem screenA102700Block05952_06016 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05952 screenA102700Boundary06016 screenA102700Rows05952_06016 :=
  screenA102700Block05952_05984.append screenA102700Block05984_06016

def screenA102700Rows05888_06016 : List CellEndpoint := screenA102700Rows05888_05952++screenA102700Rows05952_06016
theorem screenA102700Block05888_06016 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05888 screenA102700Boundary06016 screenA102700Rows05888_06016 :=
  screenA102700Block05888_05952.append screenA102700Block05952_06016

def screenA102700Rows06016_06080 : List CellEndpoint := screenA102700Rows06016_06048++screenA102700Rows06048_06080
theorem screenA102700Block06016_06080 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06016 screenA102700Boundary06080 screenA102700Rows06016_06080 :=
  screenA102700Block06016_06048.append screenA102700Block06048_06080

def screenA102700Rows06080_06144 : List CellEndpoint := screenA102700Rows06080_06112++screenA102700Rows06112_06144
theorem screenA102700Block06080_06144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06080 screenA102700Boundary06144 screenA102700Rows06080_06144 :=
  screenA102700Block06080_06112.append screenA102700Block06112_06144

def screenA102700Rows06016_06144 : List CellEndpoint := screenA102700Rows06016_06080++screenA102700Rows06080_06144
theorem screenA102700Block06016_06144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06016 screenA102700Boundary06144 screenA102700Rows06016_06144 :=
  screenA102700Block06016_06080.append screenA102700Block06080_06144

def screenA102700Rows05888_06144 : List CellEndpoint := screenA102700Rows05888_06016++screenA102700Rows06016_06144
theorem screenA102700Block05888_06144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05888 screenA102700Boundary06144 screenA102700Rows05888_06144 :=
  screenA102700Block05888_06016.append screenA102700Block06016_06144

def screenA102700Rows05632_06144 : List CellEndpoint := screenA102700Rows05632_05888++screenA102700Rows05888_06144
theorem screenA102700Block05632_06144 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05632 screenA102700Boundary06144 screenA102700Rows05632_06144 :=
  screenA102700Block05632_05888.append screenA102700Block05888_06144

end V8.RealModel.ScreenGrid
