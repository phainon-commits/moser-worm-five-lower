import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0268Block0004
import Cloud.Route.Crop.Target0268
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0268Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((268,2197,0,0),[(14148475504056880,18864634005409174),(134410517288540364,135294797007543919),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(2152720621883097,2690900777353871),(-16318180760227671,-13598483966856393),(1696583081256086,4305441243766194),(-8159090380113836,-5439393586742557),(-3586456335063273,0)]),((268,2197,1,0),[(9432317002704587,18864634005409174),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(141776198573384,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]),((268,2200,0,0),[(14148475504056880,18864634005409174),(134410517288540364,135294797007543919),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(2152720621883097,2690900777353871),(-16318180760227671,-13598483966856393),(2257911018235604,4305441243766194),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((268,2200,1,0),[(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(1282372972295984,4305441243766194),(-5439393586742557,-2719696793371279),(-4023660742856818,0)]),((268,2200,2,0),[(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(467839693898770,4305441243766194),(-2719696793371279,0),(-3887413523473963,0)]),((268,2248,0,0),[(9432317002704587,18864634005409174),(137947636164554584,138831915883558139),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(1076360310941548,1614540466412322),(-16318180760227671,-13598483966856393),(1601990195258736,4305441243766194),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((268,2248,1,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(832353121402793,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((268,2248,2,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(499043514420954,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((268,2248,3,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(0,7074237752028440),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(373382276178211,4305441243766194),(-5439393586742557,-2719696793371279),(-3571114552716658,0)]),((268,2248,4,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(255610623906682,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((268,2265,0,0),[(9432317002704587,18864634005409174),(137947636164554584,138831915883558139),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(1076360310941548,1614540466412322),(-16318180760227671,-13598483966856393),(2703095804568850,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((268,2265,1,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(1293693940895283,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((268,2265,2,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(1155946482404559,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((268,2265,3,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(804477641149221,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((268,2265,4,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(2046109970352101,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((268,2265,5,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(1463421280195980,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0268.rows batchQueries = true := by native_decide
theorem linksP268L2197S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2197S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2197S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP268L2197S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2197S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2197S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP268L2200S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2200S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2200S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP268L2200S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2200S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2200S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP268L2200S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2200S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2200S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP268L2248S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2248S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2248S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP268L2248S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2248S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2248S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP268L2248S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2248S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2248S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP268L2248S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2248S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2248S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP268L2248S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2248S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2248S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP268L2265S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP268L2265S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP268L2265S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP268L2265S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP268L2265S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP268L2265S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S5O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0268Block0004
