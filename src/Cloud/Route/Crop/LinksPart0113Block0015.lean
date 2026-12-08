import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0015
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1255,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(4282330211630409,5439393586742556),(-4984382306310359,-4305441243766195),(0,833920374073119),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]),((113,1255,1,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(2849841094827090,5439393586742556),(-5822719090322063,-4305441243766195),(0,2586724951925418),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((113,1255,2,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(1676893343685222,5439393586742556),(-6507247498707928,-4305441243766195),(0,3759086154251817),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]),((113,1255,6,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-8166394498133490,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((113,1262,0,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(0,679924198342819),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,1262,1,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10538825074313703,10708806123899408),(-6285274800850032,-4305441243766195),(0,679924198342819),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,1262,2,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6458161865649292,-4888765481901730),(0,679924198342819),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,1270,0,0),[(60131020892241743,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9858900875970883,10198862975142293),(-5783929046299565,-4305441243766195),(0,339962099171409),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]),((113,1270,1,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(9518938776799473,10198862975142293),(-5924259769536549,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1276,0,0),[(59541501079572706,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-5844963269601571,-4305441243766195),(0,339962099171409),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,1276,1,0),[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5950764714351520,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((113,1276,2,0),[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5950764714351520,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((113,1281,0,0),[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5657733861285002,-4305441243766195),(679924198342819,1019886297514229),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1244S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1244S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1244S3O0.localLedger at h
  simp at h
theorem linksP113L1244S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1244S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1244S4O0.localLedger at h
  simp at h
theorem linksP113L1255S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1255S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1255S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1255S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1255S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1255S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1255S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1255S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1255S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1255S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1255S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1255S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1257S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1257S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1257S3O0.localLedger at h
  simp at h
theorem linksP113L1262S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1262S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1262S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1262S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1262S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1262S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1262S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1262S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1262S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1270S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1270S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1270S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1270S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1270S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1270S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1276S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1276S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1276S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1276S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1276S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1276S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1276S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1276S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1276S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1281S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1281S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1281S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0015
