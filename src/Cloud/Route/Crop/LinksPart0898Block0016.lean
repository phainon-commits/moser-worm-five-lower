import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0016
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,3312,13,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-867674312848305),(-5439393586742557,0),(0,4305441243766194)]),((898,3312,14,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2068319561986472),(-5439393586742557,0),(0,3429994798824958)]),((898,3334,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-7561048738684023,-4305441243766195),(-5439393586742557,0),(0,2534011219006972)]),((898,3334,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-8449515990867913,-4305441243766195),(-5439393586742557,0),(0,3848869195847135)]),((898,3334,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-8450239449112053,-4305441243766195),(-5439393586742557,0),(0,3603666570823291)]),((898,3334,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-634369837752004),(-5439393586742557,0),(0,4305441243766194)]),((898,3334,5,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1735453109207965),(-5439393586742557,0),(0,3757750927034295)]),((898,3334,6,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1672795428312285),(-5439393586742557,0),(0,4025532078573983)]),((898,3334,7,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-7759083183226579,-4305441243766195),(-10878787173485114,-5439393586742557),(0,3650795840203798)]),((898,3334,8,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8221519278148445,-4305441243766195),(-5439393586742557,0),(0,4004099988379282)]),((898,3334,10,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-7329533453647683,-4305441243766195),(-5439393586742557,0),(0,3196461180579617)]),((898,3334,11,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-821628789682129),(-5439393586742557,0),(0,4305441243766194)]),((898,3334,12,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2004702794514147),(-5439393586742557,0),(0,3429994798824958)]),((898,3334,13,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,3482389316601816)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L3312S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3312S13O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3312S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L3312S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3312S14O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3312S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L3334S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S0O0.localLedger at h
  simp at h
theorem linksP898L3334S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L3334S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L3334S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L3334S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L3334S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L3334S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L3334S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L3334S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L3334S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S10O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L3334S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S11O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L3334S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S12O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L3334S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3334S13O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3334S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L3344S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3344S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3344S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0016
