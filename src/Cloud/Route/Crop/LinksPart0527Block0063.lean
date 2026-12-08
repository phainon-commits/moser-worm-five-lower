import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0063
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0063
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,5937,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,3091132433646556),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,5950,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(34526396183273,3399627566969554),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,5950,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(3229080932824645,3767261088295419),(-21757574346970227,-16318180760227671),(0,2909336167920447),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,5950,2,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2690900777353871,3229080932824645),(-21757574346970227,-16318180760227671),(0,2419041165991637),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,5950,3,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(0,1928559534894269),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,5970,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-27196967933712784,-24477271140341506),(1614540466412322,2152720621883097),(-19037877553598949,-16318180760227671),(0,1555838747429325),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5970,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-27196967933712784,-24477271140341506),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(0,1239882050243700),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5970,2,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-27196967933712784,-24477271140341506),(1614540466412322,2152720621883097),(-21757574346970227,-19037877553598949),(0,2120395585197683),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5970,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,3211552923074920),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5971,0,0),[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,884279719003555),(-24477271140341506,-21757574346970227),(583198137345969,2152720621883097),(-19037877553598949,-16318180760227671),(0,1925397647667885),(-5439393586742557,-4079545190056918),(31615989960081,2152720621883097)]),((527,5976,0,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,1768559438007110),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,3251502373785488),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5990,0,0),[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(0,2018097580669858),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,6060,1,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,3537118876014220),(-13598483966856393,-10878787173485114),(1489092518647932,2152720621883097),(-16318180760227671,-10878787173485114),(0,1226864125304808),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,6060,2,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,2330999756444216),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((527,6060,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,2172457917466026),(-6799241983428197,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L5937S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5937S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5937S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L5950S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5950S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5950S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L5950S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5950S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5950S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L5950S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5950S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5950S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L5950S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5950S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5950S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L5970S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5970S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5970S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L5970S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5970S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5970S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L5970S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5970S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5970S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L5970S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5970S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5970S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L5971S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5971S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5971S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L5976S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5976S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5976S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L5990S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5990S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5990S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L6060S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S0O0.localLedger at h
  simp at h
theorem linksP527L6060S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L6060S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L6060S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L6060S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L6060S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0063
