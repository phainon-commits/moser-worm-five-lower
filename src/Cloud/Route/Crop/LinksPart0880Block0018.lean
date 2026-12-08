import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0018
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12219,8,0),[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(0,3537118876014220),(14329165624511520,14958332363542030),(-8847725711071893,-8610882487532389),(12238635570170752,12939528438306617),(-9687242798473938,-9420990709079733),(2719696793371278,4079545190056917),(-4305441243766195,-3396600427444020)]),((880,12219,20,0),[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(14329035200266311,14958332363542030),(-8847774710235838,-8610882487532389),(12238635570170752,12939636524697674),(-9687242798473938,-9421029620180514),(4079545190056917,5439393586742556),(-4200565739099633,-2152720621883098)]),((880,12232,1,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3153500443014203)]),((880,12232,2,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12098586051694501,12238635570170752),(-10281408101632480,-10225422953944712),(12238635570170752,12665351454720122),(-11839963420357035,-11597039977032609),(2719696793371278,3766950520065117),(-4305441243766195,-4082023070571896)]),((880,12232,3,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2370730872644848)]),((880,12232,4,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2389225174730622)]),((880,12232,5,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3072932126544455)]),((880,12232,6,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3213897677184913)]),((880,12232,27,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4304650051383658,-2152720621883098)]),((880,12233,2,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2550327940600920)]),((880,12233,3,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2536657894435984)]),((880,12251,2,0),[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-9612761186972574,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]),((880,12279,1,0),[(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2202264541239814)]),((880,12279,2,0),[(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(0,3537118876014220),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2648167021209678)]),((880,12279,11,0),[(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-3974608976867379,-2152720621883098)]),((880,12286,0,0),[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-9149062643003164,-8879972565267777),(10878787173485113,12238635570170752),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2682068678052642)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12219S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12219S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12219S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12219S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12219S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12219S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12232S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12232S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12232S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12232S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12232S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12232S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12232S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12232S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12232S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12232S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12232S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12232S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12232S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12232S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12232S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12232S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12232S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12232S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12232S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12232S27O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12232S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12233S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12233S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12233S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12233S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12233S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12233S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12251S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12251S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12251S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12279S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12279S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12279S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12279S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12279S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12279S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L12279S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12279S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12279S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L12286S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12286S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12286S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0018
