import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0910Block0000
import Cloud.Route.Crop.Target0910
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0910Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((910,1202,0,0),[(0,1179039625338073),(339563412097365133,353711887601422013),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4349523918070777,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1202,1,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4739995373251024,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1202,2,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4804954573700275,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1202,3,0),[(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4951069360010684,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1202,4,0),[(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4839426206112080,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1202,5,0),[(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5192912660000479,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1202,6,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15689347828001540),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1202,7,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16186307436802918),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1202,8,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-10878787173485114,-6338756667720921),(6458161865649291,7866224178649694),(-16318180760227671,-10878787173485114),(6492903714038737,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]),((910,1362,0,0),[(57772941641565597,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-10878787173485114),(0,2856164148703919),(-5439393586742557,0),(0,4305441243766194)]),((910,1362,1,0),[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,3769075498513295),(-5439393586742557,0),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0910.rows batchQueries = true := by native_decide
theorem linksP910L1202S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S0O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP910L1202S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S1O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP910L1202S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S2O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP910L1202S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S3O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP910L1202S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S4O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP910L1202S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S5O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP910L1202S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S6O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP910L1202S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S7O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP910L1202S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1202S8O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1202S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP910L1362S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1362S0O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1362S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP910L1362S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P910L1362S1O0.localLedger k = some b → Target0910.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P910L1362S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0910Block0000
