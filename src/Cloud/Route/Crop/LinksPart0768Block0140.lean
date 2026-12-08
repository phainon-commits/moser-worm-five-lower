import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0140
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0140
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27613,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9669735685426482,-9149062643003164),(-13450434794434036,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3573261148443047,-2152720621883098)]),((768,27613,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3585577232416010,-2152720621883098)]),((768,27613,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9655305431644447,-9149062643003164),(-13420962517896583,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1054833825298657)]),((768,27613,5,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-431403771473491)]),((768,27613,6,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-394990186902365)]),((768,27619,1,0),[(70742377520284405,71921417145622478),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-9418152720738551,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3013675564087366,-2152720621883098)]),((768,27619,5,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1236542180760041)]),((768,27620,1,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-13506533793120384,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3594439595906735,-2152720621883098)]),((768,27620,3,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3597048080810908,-2152720621883098)]),((768,27620,4,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9676668346548871,-9149062643003164),(-13477047825640063,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1037007497109614)]),((768,27620,5,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-413985289266703)]),((768,27620,6,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-401406195075502)]),((768,27624,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9494261753001261,-9149062643003164),(-13070345397402773,-12238635570170754),(-10225422953944712,-9802505405321066),(-2719696793371279,-1359848396685640),(-3403536691446112,-2152720621883098)]),((768,27624,3,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3488651121523712,-2152720621883098)]),((768,27624,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9457725670520270,-9149062643003164),(-13023464006145757,-12238635570170754),(-10225422953944712,-9857281426580877),(-2719696793371279,-1359848396685640),(-2152720621883098,-1227218648667473)]),((768,27624,5,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-540993283942014)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27613S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27613S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27613S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27613S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27613S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27613S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27613S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27613S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27613S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27613S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27613S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27613S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27613S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27613S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27613S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27619S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27619S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27619S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27619S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27619S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27619S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27620S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27620S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27620S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27620S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27620S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27620S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27620S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27620S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27620S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27620S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27620S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27620S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27620S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27620S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27620S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27624S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27624S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27624S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27624S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27624S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27624S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27624S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27624S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27624S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27624S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27624S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27624S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0140
