import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0054
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0054
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4411,6,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-15154253899283411,-10878787173485114),(12916323731298582,14855456997541977),(-10878787173485114,-6351553375846117),(12916323731298582,15583410194398860),(-8159090380113836,-5439393586742557),(616829578211291,4305441243766194)]),((527,4466,0,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,15032755223060435),(-21757574346970227,-19826038833442191),(7513152776502951,8440714876332120),(-20865558258279969,-19037877553598949),(10618356617113234,12780121187624032),(-8159090380113836,-6799241983428197),(0,538180155470774)]),((527,4466,2,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(4739375677942298,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]),((527,4466,3,0),[(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6195065178298008,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,11678996122763528),(-8159090380113836,-6799241983428197),(0,1076360310941548)]),((527,4466,5,0),[(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(5169861435667746,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12822329643907689),(-8159090380113836,-6799241983428197),(0,1076360310941548)]),((527,4468,0,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(6099168049848572,8610882487532388),(-16318180760227671,-13598483966856393),(9140798357542952,12916323731298582),(-8159090380113836,-5439393586742557),(0,538180155470774)]),((527,4478,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9046875607170155,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4478,1,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(8610882487532388,12029371850317311),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4478,2,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(8610882487532388,12281577032329760),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4478,3,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(8610882487532388,12899772101948071),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4736,0,0),[(9432317002704587,14148475504056880),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(9215287174803720,12916323731298582),(-10878787173485114,-8159090380113836),(15607224508652453,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,3,0),[(9432317002704587,14148475504056880),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12715285205660585),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,4,0),[(9432317002704587,14148475504056880),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12203125767972847),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,5,0),[(9432317002704587,14148475504056880),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,11691640068789364),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,14,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,16966613358032117),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,15,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,16966578770386978),(-2719696793371279,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4411S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4411S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4411S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4466S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4466S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4466S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4466S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4466S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4466S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4466S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4466S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4466S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4466S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4466S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4466S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4468S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4468S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4468S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4478S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4478S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4478S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4478S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4478S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4478S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4478S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4478S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4478S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4478S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4478S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4478S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4736S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4736S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L4736S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L4736S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L4736S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L4736S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0054
