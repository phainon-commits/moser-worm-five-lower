import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0723Block0000
import Cloud.Route.Crop.Target0723
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0723Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((723,275,1,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,-17080532090750),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]),((723,275,2,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,-642061985915553),(-5439393586742557,0),(-8610882487532389,-8072702332061615),(0,5439393586742556),(0,4305441243766194)]),((723,326,0,0),[(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-2343506793041378),(5439393586742556,10878787173485113),(0,8610882487532388)]),((723,459,1,0),[(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-13454964334795260,-8610882487532389),(0,10878787173485113),(0,4172402749045849)]),((723,616,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-144941688679470),(2719696793371278,5439393586742556),(0,4305441243766194)]),((723,616,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1380497400977132),(0,2719696793371278),(0,4223971486795033)]),((723,616,2,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-763435076737098),(2719696793371278,5439393586742556),(0,4305441243766194)]),((723,616,3,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-1999386385226028),(0,2719696793371278),(0,3903815273028876)]),((723,616,4,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-41558496785434),(2719696793371278,5439393586742556),(0,4305441243766194)]),((723,616,5,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1380497400977132),(0,2719696793371278),(0,4305441243766194)]),((723,616,6,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-714422942424380),(2719696793371278,5439393586742556),(0,4305441243766194)]),((723,616,7,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(0,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-1999386385226028),(0,2719696793371278),(0,4305441243766194)]),((723,712,1,0),[(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8153045108262023,0),(0,10878787173485113),(2152720621883097,4305441243766194)]),((723,712,4,0),[(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-6297929555514973,0),(0,10878787173485113),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0723.rows batchQueries = true := by native_decide
theorem linksP723L275S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L275S1O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L275S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP723L275S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L275S2O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L275S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP723L326S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L326S0O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L326S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP723L459S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L459S0O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L459S0O0.localLedger at h
  simp at h
theorem linksP723L459S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L459S1O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L459S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP723L459S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L459S2O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L459S2O0.localLedger at h
  simp at h
theorem linksP723L616S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L616S0O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L616S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP723L616S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L616S1O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L616S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP723L616S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L616S2O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L616S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP723L616S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L616S3O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L616S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP723L616S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L616S4O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L616S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP723L616S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L616S5O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L616S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP723L616S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L616S6O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L616S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP723L616S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L616S7O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L616S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP723L712S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L712S1O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L712S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP723L712S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L712S4O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L712S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0723Block0000
