import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0256
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0256
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34645,14,0),[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2286418443588889)]),((768,34650,0,0),[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-7534522176590841,-6996342021120067),(-12068654520585049,-11898673470999344),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-333406164157850)]),((768,34650,1,0),[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-59308443924797)]),((768,34651,1,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-103769420598079)]),((768,34651,4,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-20748984203221)]),((768,34651,7,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-84763509594635)]),((768,34652,0,0),[(70152857707615368,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-7534522176590841,-6996342021120067),(-12068654520585049,-11898673470999344),(-9149062643003164,-8610882487532389),(-4759469388399738,-4079545190056918),(-1076360310941549,-340414485753979)]),((768,34652,2,0),[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-103200886181120)]),((768,34652,5,0),[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-20153067900527)]),((768,34652,8,0),[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-84183445962630)]),((768,34652,11,0),[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-17579891217433)]),((768,34654,4,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-188128687090162)]),((768,34654,10,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-169986026063293)]),((768,34655,2,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-190629085603278)]),((768,34655,8,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-172538306044116)]),((768,34659,2,0),[(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-31621033991663)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34645S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34645S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34645S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34650S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34650S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34650S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34650S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34650S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34650S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34651S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34651S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34651S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34651S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34651S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34651S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34651S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34651S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34651S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34652S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34652S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34652S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34652S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34652S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34652S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34652S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34652S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34652S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34652S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34652S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34652S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34652S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34652S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34652S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34654S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34654S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34654S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34654S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34654S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34654S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34655S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34655S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34655S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34655S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34655S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34655S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34659S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34659S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34659S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0256
