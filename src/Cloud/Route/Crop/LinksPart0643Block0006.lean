import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0006
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,3748,9,0),[(56593902016227524,66026219018932111),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,4232461312524581)]),((643,3749,0,0),[(66026219018932111,75458536021636699),(336910572940354467,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-2421810699618486,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2579926317927939),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((643,3749,1,0),[(66026219018932111,75458536021636699),(336910572940354467,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-2421810699618486,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2563631934188142),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,3749,4,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,3926119980687377)]),((643,3749,6,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,3653634909408893)]),((643,3749,7,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,4145041760013707)]),((643,3749,8,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2376033590990099),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((643,3749,9,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2376033590990099),(-2719696793371279,0),(0,4305441243766194)]),((643,3749,11,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,4148411893686861)]),((643,3749,12,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,3804336882155755)]),((643,3770,3,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-4305441243766195,-2346993660016873),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((643,3770,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-714154167598619),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((643,3770,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-625180332784347),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((643,3770,9,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-714154167598619),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((643,3804,1,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2525850696482176),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L3748S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3748S9O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3748S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L3749S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L3749S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L3749S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L3749S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L3749S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L3749S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L3749S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S9O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L3749S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S11O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L3749S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3749S12O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3749S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L3753S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3753S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3753S0O0.localLedger at h
  simp at h
theorem linksP643L3770S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3770S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3770S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L3770S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3770S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3770S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L3770S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3770S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3770S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L3770S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3770S9O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3770S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L3804S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3804S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3804S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0006
