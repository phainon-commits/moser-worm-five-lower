import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0020
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,14868,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-14867976283930127,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14868,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-15355018606064064,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14868,2,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-15639058112546530,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14873,0,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-11594692340618855,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14873,1,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-11968124336536953,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14873,2,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-10225422953944712),(-19037877553598949,-16318180760227671),(-12340653450801756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14873,5,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12027921330949327,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14873,13,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8826380810565977),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14901,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-5469322708426209),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14901,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-8610882487532389,-5983754122053963),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14901,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-8610882487532389,-6498088978505707),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14901,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-10225422953944712),(-19037877553598949,-16318180760227671),(-8610882487532389,-7011316309737087),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14901,4,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5030767941320394),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14901,5,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5473822705173878),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14901,6,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-5367217097674466),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14901,8,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-4475634075124376),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L14868S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14868S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14868S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L14868S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14868S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14868S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L14868S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14868S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14868S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L14873S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14873S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14873S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L14873S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14873S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14873S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L14873S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14873S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14873S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L14873S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14873S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14873S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L14873S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14873S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14873S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L14901S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14901S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14901S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L14901S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14901S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14901S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L14901S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14901S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14901S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L14901S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14901S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14901S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L14901S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14901S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14901S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L14901S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14901S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14901S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L14901S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14901S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14901S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L14901S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14901S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14901S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0020
