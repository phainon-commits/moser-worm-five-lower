import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0005
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,3697,0,0),[(70742377520284405,73100456770960552),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-23117422743655867,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-7987079895946047,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4034706451446892)]),((643,3697,1,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(-4156218613424930,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-1859796414055754),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((643,3697,4,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-1430764058002051),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((643,3697,5,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-1430764058002051),(-2719696793371279,0),(0,4305441243766194)]),((643,3697,7,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-7748665096280576,-4305441243766195),(-5439393586742557,0),(0,3478942081303042)]),((643,3697,8,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(-4156218613424930,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-1859796414055754),(-5439393586742557,0),(0,4305441243766194)]),((643,3747,0,0),[(66026219018932111,75458536021636699),(336910572940354467,337794852659358022),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(-2421810699618486,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2432858930224349),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((643,3747,1,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(-3014925763343924,-2152720621883098),(-21757574346970227,-19037877553598949),(-4305441243766195,-3062976649352175),(-2719696793371279,0),(416446056103098,3995726895952075)]),((643,3747,2,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(-3229080932824647,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2322126584314384),(-2719696793371279,0),(0,4305441243766194)]),((643,3747,3,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-8421285987251674,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4195253653267157)]),((643,3747,4,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-8390746537746519,-4305441243766195),(-2719696793371279,0),(0,3932693074415516)]),((643,3747,5,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-1919615025746340),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((643,3747,6,0),[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-1919615025746340),(-2719696793371279,0),(0,4305441243766194)]),((643,3748,3,0),[(56593902016227524,66026219018932111),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,4229549465149509)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L3697S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3697S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3697S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L3697S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3697S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3697S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L3697S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3697S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3697S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L3697S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3697S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3697S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L3697S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3697S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3697S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L3697S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3697S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3697S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L3747S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3747S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3747S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L3747S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3747S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3747S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L3747S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3747S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3747S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L3747S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3747S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3747S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L3747S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3747S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3747S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L3747S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3747S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3747S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L3747S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3747S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3747S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L3747S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3747S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3747S7O0.localLedger at h
  simp at h
theorem linksP643L3748S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3748S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3748S0O0.localLedger at h
  simp at h
theorem linksP643L3748S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3748S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3748S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0005
