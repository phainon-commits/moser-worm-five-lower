import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0622Block0000
import Cloud.Route.Crop.Target0622
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0622Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((622,407,0,0),[(14148475504056880,16506554754733027),(252903999635016739,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4529921545896610,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((622,427,0,0),[(0,9432317002704587),(226375608064910089,240524083568966969),(21222713256085320,28296951008113761),(5439393586742556,10878787173485113),(8610882487532388,13535828087400563),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,10763603109415485)]),((622,427,1,0),[(0,18864634005409174),(240524083568966969,254672559073023850),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(8610882487532388,15331276349404507),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,12916323731298582)]),((622,817,1,0),[(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4155780503253180)]),((622,817,8,0),[(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,3937453199077662)]),((622,915,0,0),[(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12328559304218430),(-2719696793371279,0),(0,4305441243766194)]),((622,915,1,0),[(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,11708324284112905),(-2719696793371279,0),(0,4305441243766194)]),((622,915,9,0),[(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,11028447913998129),(-2719696793371279,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0622.rows batchQueries = true := by native_decide
theorem linksP622L407S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L407S0O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L407S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP622L427S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L427S0O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L427S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP622L427S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L427S1O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L427S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP622L427S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L427S2O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L427S2O0.localLedger at h
  simp at h
theorem linksP622L427S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L427S3O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L427S3O0.localLedger at h
  simp at h
theorem linksP622L817S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L817S1O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L817S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP622L817S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L817S8O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L817S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP622L915S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L915S0O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L915S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP622L915S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L915S1O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L915S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP622L915S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P622L915S9O0.localLedger k = some b → Target0622.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P622L915S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0622Block0000
