import Paper.IntegerThresholdRisk
import Paper.ApproxCurveRun

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

namespace Paper

private theorem thresholdChoose_0 : (512 : ℕ).choose 0 = 1 := Nat.choose_zero_right _

private theorem thresholdChoose_16 : (512 : ℕ).choose 16 = 841141456821158064519401490400 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_0 (by decide +kernel)

private theorem thresholdChoose_32 : (512 : ℕ).choose 32 = 702814253655938225018039814641109516123603866169840 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_16 (by decide +kernel)

private theorem thresholdChoose_48 : (512 : ℕ).choose 48 = 91875941080492636054200656601779933843060239027123318971902608164000 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_32 (by decide +kernel)

private theorem thresholdChoose_64 : (512 : ℕ).choose 64 = 31944190330239860696078559908922127517859412531596033356339050298029882731339771000 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_48 (by decide +kernel)

private theorem thresholdChoose_80 : (512 : ℕ).choose 80 = 113719551425878050452830187150740787820353332954058668336647175220291899316436868900912110998880 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_64 (by decide +kernel)

private theorem thresholdChoose_96 : (512 : ℕ).choose 96 = 9116446109925421070251227609779775740132396028989956368715904067969380102850962604295796341888814537499600 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_80 (by decide +kernel)

private theorem thresholdChoose_112 : (512 : ℕ).choose 112 = 27502239624328014156017895488592555280270158748282051381956357568586059076302599133635150473486767580628991713369120 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_96 (by decide +kernel)

private theorem thresholdChoose_128 : (512 : ℕ).choose 128 = 4462948667719540169329779376768164487451002775710324866543865388991060083485968174215585819306349455644382502945540999364380 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_112 (by decide +kernel)

private theorem thresholdChoose_144 : (512 : ℕ).choose 144 = 50487607379019766668445122476830415036657350469385129040639194437321630507042708065158981305730298939617731447473212910680889404000 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_128 (by decide +kernel)

private theorem thresholdChoose_160 : (512 : ℕ).choose 160 = 48301503443499827943695225247548343537008325678090735035218902397819809645116963790498291632660216134771272896362693752375072712265502960 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_144 (by decide +kernel)

private theorem thresholdChoose_176 : (512 : ℕ).choose 176 = 4522407549741014541826656212544179918332293066463087190154875304608248840282719252294264983570665508634348012338840707794533597768966635959840 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_160 (by decide +kernel)

private theorem thresholdChoose_192 : (512 : ℕ).choose 192 = 46289190049390188688089313708967183483511658303416669872431036139682351844523029799777618375822850362978807244447321987095771380612848708411126600 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_176 (by decide +kernel)

private theorem thresholdChoose_208 : (512 : ℕ).choose 208 = 56277028394484700102836349103728744077729860767223774418665261120887297652483588736389060575906562637611111388292288811062934541482981060007852050400 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_192 (by decide +kernel)

private theorem thresholdChoose_224 : (512 : ℕ).choose 224 = 8632482083915555363675867021368736654263828718491871230676665005466053174656034167582305641694204616829958468710090051391386354120637379567652717042000 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_208 (by decide +kernel)

private theorem thresholdChoose_240 : (512 : ℕ).choose 240 = 174069194027672738088476950875713280452522738003204904079739215706017797386250011865285603255277125816737190804059759656125213365106616582265246790621600 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_224 (by decide +kernel)

private theorem thresholdChoose_256 : (512 : ℕ).choose 256 = 472553303154964924989004370051186389478210715642481882577328859153566070336566100844650299634054239969857431328433974960326174706663509667348266572071494 := by
  exact choose_eq_of_block (len := 16) thresholdChoose_240 (by decide +kernel)

private theorem thresholdChoose_257 : (512 : ℕ).choose 257 = 470714574348914477810058827755267376289579545542705688481697229351412116755489968156538819868941188452464989961397266886550586478232912353467534017316352 := by
  exact choose_eq_of_block (len := 1) thresholdChoose_256 (by decide +kernel)

private theorem thresholdChoose_274 : (512 : ℕ).choose 274 = 133480508133837440934133283899239509194362507043445807572175094421234470442973459006347185940518915762252951318425547630749742501838393721541329856288000 := by
  exact choose_eq_of_block (len := 17) thresholdChoose_257 (by decide +kernel)

private theorem thresholdTail_274 : thresholdTailCount 512 274 = 816722362463141153613824514654426572931086679557330278091564369540942514886780162405281375972848010330131285059236033730131677826911787092802951477273085 := by
  have hc := thresholdTailCount_compressed (m := 256) (k := 274) (by decide) (by decide)
  change thresholdTailCount 512 274 = (2^512 - (512 : ℕ).choose 256)/2 -
    ∑ j ∈ Finset.Ico 257 274, (512 : ℕ).choose j at hc
  rw [hc, ← thresholdTailBlock_eq 512 257 17,
    thresholdChoose_256, thresholdChoose_257]
  decide +kernel

/-- The original integer threshold and displayed MSE upper bound for this Table 2 row. -/
theorem table2IntegerThreshold_512_4_262144 :
    Table2ThresholdCertificate 262144 512 4 274 (212 / 10^6) := by
  apply table2ThresholdCertificate_of_counts (M := 816722362463141153613824514654426572931086679557330278091564369540942514886780162405281375972848010330131285059236033730131677826911787092802951477273085) (A := 36573659228671458815952519788391625519255326929904151274775975871418244901374727767739128947702182918857308661248600050825429445503719879702324380622912000)
    (gFloor := 6695518 / 10^8) (by decide) (by decide) (by decide) thresholdTail_274
    (by rw [thresholdChoose_274])
  · norm_num
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num [thresholdScoreFromCounts]
  · norm_num
  · norm_num [directInversionErrorFactor]

end Paper
