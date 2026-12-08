import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0129
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0129
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27568,0,0),[(70742377520284405,71921417145622478),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-13258521867684984,-12918559768513574),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9816771367788695),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27568,3,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-10001949296403004),(-5439393586742557,-4079545190056918),(-2152720621883098,-1356925920815445)]),((768,27568,4,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9555842172866073),(-4079545190056918,-2719696793371279),(-2152720621883098,-943387388631777)]),((768,27568,6,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9514195765815912),(-2719696793371279,-1359848396685640),(-4177609630791030,-2152720621883098)]),((768,27568,7,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9995767475410490),(-1359848396685640,0),(-3163177777893498,-2152720621883098)]),((768,27568,9,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9514195765815912),(-2719696793371279,-1359848396685640),(-2152720621883098,-936512373584618)]),((768,27568,10,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9514195765815912),(-1359848396685640,0),(-2152720621883098,-969012510223545)]),((768,27568,11,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8985391744481353),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27568,12,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8673027118358518),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27568,15,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9327629287364492),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,27568,16,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8717718679332722),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,27568,18,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9537682938592576,-9149062643003164),(-13342758411087219,-12238635570170754),(-10170146132406336,-9195588790321571),(-4079545190056918,-2719696793371279),(-2152720621883098,-1661862129568910)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27567S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27567S34O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27567S34O0.localLedger at h
  simp at h
theorem linksP768L27568S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27568S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S2O0.localLedger at h
  simp at h
theorem linksP768L27568S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27568S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27568S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S5O0.localLedger at h
  simp at h
theorem linksP768L27568S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27568S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27568S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S8O0.localLedger at h
  simp at h
theorem linksP768L27568S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27568S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27568S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27568S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27568S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27568S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27568S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27568S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27568S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0129
