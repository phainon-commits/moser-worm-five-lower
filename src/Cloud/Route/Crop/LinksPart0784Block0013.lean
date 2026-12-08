import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0013
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,10709,6,0),[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9343564824285980,-8610882487532389),(-2719696793371279,-2039772595028460),(-10379755908855146,-9102306631959772),(1359848396685639,2719696793371278),(-2152720621883098,-1372965941248288)]),((784,10711,5,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-427437721497644)]),((784,10711,6,0),[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-561434582218694)]),((784,10714,0,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-9192183348427340,-8610882487532389),(-1359848396685640,-1019886297514230),(-10710090978355100,-9918548395911625),(0,1359848396685639),(-2152720621883098,-1614056959956328)]),((784,10726,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-7434521368160944,-5439393586742557),(-13887152092891884,-12916323731298583),(-2719696793371279,-287568166862503),(-12543649781269764,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,10772,0,0),[(66026219018932111,70742377520284405),(344426950551884685,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-6799241983428197,-6119317785085377),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3862047088644792,-2152720621883098)]),((784,10772,1,0),[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-8907689879102434),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,10774,4,0),[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9066412582641659),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,10791,5,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2617163520798919)]),((784,10791,6,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2248734483634874)]),((784,10792,8,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(2719696793371278,4637665663381823),(-3898567318455094,-2152720621883098)]),((784,10792,10,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2228157717081403)]),((784,10792,11,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2207585273983575)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L10590S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10590S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10590S6O0.localLedger at h
  simp at h
theorem linksP784L10709S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10709S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10709S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L10711S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10711S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10711S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L10711S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10711S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10711S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L10714S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10714S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10714S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L10726S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10726S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10726S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L10772S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10772S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10772S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L10772S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10772S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10772S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L10774S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10774S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10774S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L10791S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10791S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10791S0O0.localLedger at h
  simp at h
theorem linksP784L10791S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10791S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10791S1O0.localLedger at h
  simp at h
theorem linksP784L10791S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10791S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10791S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L10791S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10791S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10791S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L10792S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10792S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10792S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L10792S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10792S10O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10792S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L10792S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10792S11O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10792S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0013
