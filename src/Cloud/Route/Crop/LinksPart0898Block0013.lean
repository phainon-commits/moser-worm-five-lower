import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0013
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,2703,2,0),[(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-5500074727833776),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]),((898,2708,2,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-400491784207161),(-5439393586742557,0),(1076360310941548,2152720621883097)]),((898,2708,3,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-462739457392765),(-5439393586742557,0),(1076360310941548,2152720621883097)]),((898,2708,4,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-126532414554661),(-5439393586742557,0),(1076360310941548,2152720621883097)]),((898,2708,6,0),[(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-5604432138399205),(-5439393586742557,0),(1076360310941548,2152720621883097)]),((898,2708,7,0),[(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4603919650941980),(-5439393586742557,0),(1076360310941548,2152720621883097)]),((898,2864,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-7638424183161950,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((898,2864,5,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1255040806301458),(-5439393586742557,0),(0,4305441243766194)]),((898,2864,6,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4380837266135899),(-5439393586742557,0),(0,4305441243766194)]),((898,2867,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-7075089442188475,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((898,2867,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-7458233360631005,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((898,2867,3,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8304366776317613,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]),((898,2867,4,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-270107170675232),(-5439393586742557,0),(0,4305441243766194)]),((898,2867,5,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-719928863184818),(-5439393586742557,0),(0,4305441243766194)]),((898,2867,6,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-60485144435436),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L2703S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2703S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2703S1O0.localLedger at h
  simp at h
theorem linksP898L2703S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2703S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2703S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L2708S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2708S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2708S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2708S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2708S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2708S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2708S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2708S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2708S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2708S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2708S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2708S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2708S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2708S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2708S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2864S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2864S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2864S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2864S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2864S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2864S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2864S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2864S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2864S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2867S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2867S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2867S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2867S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2867S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2867S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L2867S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2867S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2867S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L2867S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2867S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2867S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L2867S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2867S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2867S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L2867S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2867S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2867S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0013
