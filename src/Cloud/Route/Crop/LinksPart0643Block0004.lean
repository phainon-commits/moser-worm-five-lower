import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0004
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,3227,0,0),[(70742377520284405,71921417145622478),(332489174345336692,336026293221350912),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(-6364298923079546,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((643,3321,0,0),[(66026219018932111,75458536021636699),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-12909686506311749,-8610882487532389),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((643,3321,1,0),[(66026219018932111,75458536021636699),(297117985585194491,311266461089251372),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-14674964974267954,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,2,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-3676773323430411),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,3,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-2835441825810491),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,4,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-84302340992793),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,6,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-84302340992793),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,7,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-21633491890612855,-10878787173485114),(-8610882487532389,-100630591801787),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,8,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4266982664676271),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,9,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4266982664676271),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,10,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1515838856402930),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3321,11,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1515838856402930),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,3487,0,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(218417090593878093,219301370312881648),(-21757574346970227,-20397725950284588),(-538180155470775,0),(-19037877553598949,-16318180760227671),(-2152720621883098,-481764103370659),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((643,3526,0,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-14958332363542032),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1134354424351094),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((643,3601,0,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-581608546821493),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((643,3601,1,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(218417090593878093,219301370312881648),(-16318180760227671,-13598483966856393),(-1852614433657995,0),(-21757574346970227,-19037877553598949),(-4305441243766195,-1385092513748931),(-5439393586742557,-2719696793371279),(2152720621883097,4279727491333760)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L3227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3227S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L3321S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L3321S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L3321S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L3321S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L3321S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L3321S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L3321S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L3321S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L3321S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S9O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L3321S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S10O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L3321S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3321S11O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3321S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L3487S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3487S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3487S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L3526S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3526S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3526S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L3601S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3601S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3601S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP643L3601S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L3601S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L3601S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0004
