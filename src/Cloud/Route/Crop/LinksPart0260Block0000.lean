import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0260Block0000
import Cloud.Route.Crop.Target0260
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0260Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((260,303,0,0),[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-8159090380113836,-5439393586742557),(-4148233911429588,0)]),((260,303,5,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-8334427042822415,-4305441243766195)]),((260,303,8,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-5439393586742557,0),(-7742500569110631,-4305441243766195)]),((260,303,9,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-5439393586742557,0),(-7448998459379104,-4305441243766195)]),((260,303,10,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-5439393586742557,0),(-7602252712106791,-4305441243766195)]),((260,303,13,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-5439393586742557,0),(-8499117556299861,-4305441243766195)]),((260,306,0,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-3756902088576528,0)]),((260,306,8,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8257886745859387,-4305441243766195)]),((260,306,10,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-7971630027208375,-4305441243766195)]),((260,306,12,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,0),(-7903024712500804,-4305441243766195)]),((260,306,13,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7148983784298430,-4305441243766195)]),((260,306,14,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,0),(-8444828644375745,-4305441243766195)]),((260,306,15,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7690787716173372,-4305441243766195)]),((260,306,17,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7522731392478414,-4305441243766195)]),((260,333,2,0),[(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(104787594401835,2152720621883097),(-5439393586742557,-2719696793371279),(-8051887775447819,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0260.rows batchQueries = true := by native_decide
theorem linksP260L303S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L303S0O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L303S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP260L303S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L303S5O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L303S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP260L303S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L303S6O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L303S6O0.localLedger at h
  simp at h
theorem linksP260L303S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L303S8O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L303S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP260L303S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L303S9O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L303S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP260L303S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L303S10O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L303S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP260L303S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L303S13O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L303S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP260L306S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L306S0O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L306S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP260L306S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L306S8O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L306S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP260L306S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L306S10O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L306S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP260L306S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L306S12O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L306S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP260L306S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L306S13O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L306S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP260L306S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L306S14O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L306S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP260L306S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L306S15O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L306S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP260L306S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L306S17O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L306S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP260L333S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L333S2O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L333S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0260Block0000
