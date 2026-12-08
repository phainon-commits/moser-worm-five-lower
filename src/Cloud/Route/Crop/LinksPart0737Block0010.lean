import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0010
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1816,0,0),[(57772941641565597,58951981266903670),(328952055469322472,332489174345336692),(212227132560853208,219301370312881648),(11859622893738401,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((737,1859,2,0),[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,-97736758825224)]),((737,1859,3,0),[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-8610882487532389,-6775994222007724),(-5439393586742557,0),(-4305441243766195,-338196553009491)]),((737,1859,6,0),[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,5387198668501184),(-8610882487532389,-6775995663159604),(-5439393586742557,0),(-4305441243766195,0)]),((737,1903,3,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-8610882487532389,-6534030585835885),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((737,1983,0,0),[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(530880721194732,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((737,2512,1,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10233576991286044),(-13803754795280208,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-727998593141126)]),((737,2512,2,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-14711140768778755,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-194257185463088)]),((737,2512,3,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-14711160944905086,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]),((737,2512,5,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-850385534310785),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((737,2512,6,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1816S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1816S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1816S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1859S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1859S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1859S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1859S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1859S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1859S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L1859S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1859S6O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1859S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L1903S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1903S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1903S0O0.localLedger at h
  simp at h
theorem linksP737L1903S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1903S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1903S2O0.localLedger at h
  simp at h
theorem linksP737L1903S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1903S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1903S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP737L1983S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1983S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1983S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP737L2143S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2143S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2143S0O0.localLedger at h
  simp at h
theorem linksP737L2512S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S0O0.localLedger at h
  simp at h
theorem linksP737L2512S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP737L2512S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP737L2512S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP737L2512S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S4O0.localLedger at h
  simp at h
theorem linksP737L2512S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP737L2512S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S6O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0010
