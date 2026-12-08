import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0139Block0000
import Cloud.Route.Crop.Target0139
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0139Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((139,353,0,0),[(61310060517579817,63668139768255964),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(-2452199188464130,0),(-10878787173485114,-5485418213206461),(3010243460883339,5534998881936140)]),((139,353,1,0),[(61310060517579817,63668139768255964),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-23117422743655867),(2152720621883097,3229080932824645),(-21757574346970227,-16318180760227671),(-3899055148366731,0),(-10878787173485114,-5475520382089412),(3010029449829046,5539422497634128)]),((139,353,3,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326926093968159,0),(-10878787173485114,-5439393586742557),(855206907927863,7295319066846594)]),((139,353,4,0),[(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5660435300485484,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((139,353,5,0),[(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5660407918599749,0),(-5439393586742557,0),(0,8610882487532388)]),((139,353,6,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326943387790728,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((139,353,7,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-5326900153234306,0),(-5439393586742557,0),(0,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0139.rows batchQueries = true := by native_decide
theorem linksP139L353S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S0O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP139L353S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S1O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP139L353S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S2O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S2O0.localLedger at h
  simp at h
theorem linksP139L353S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S3O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP139L353S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S4O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP139L353S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S5O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP139L353S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S6O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP139L353S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S7O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP139L353S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S8O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S8O0.localLedger at h
  simp at h
theorem linksP139L353S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S9O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S9O0.localLedger at h
  simp at h
theorem linksP139L353S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P139L353S10O0.localLedger k = some b → Target0139.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P139L353S10O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0139Block0000
