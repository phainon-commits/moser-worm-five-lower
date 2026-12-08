import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0655Block0003
import Cloud.Route.Crop.Target0655
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0655Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((655,3880,1,0),[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-20397725950284588),(2520215072052469,7094091029736277),(-21757574346970227,-16318180760227671),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(259433999846334,8610882487532388)]),((655,3880,2,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(2959653985837131,8447368674565582),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]),((655,3880,3,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(2301585125981992,8399883440670528),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,12693590105247646)]),((655,3880,4,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(2499524454500419,8416680065840769),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]),((655,3880,5,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(329136031135162,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]),((655,3880,6,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(329113693281010,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]),((655,3880,7,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(3449529612568640,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,11928448704683729)]),((655,3880,8,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(329113693281010,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,16986276434293186)]),((655,3890,1,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(558636585842201,4305441243766194)]),((655,3908,0,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,2096022104014354),(-5439393586742557,0),(0,8610882487532388)]),((655,3908,2,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,7256611168481300),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(8610882487532388,15784755685387459)]),((655,3908,3,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(8610882487532388,17214275308740475)]),((655,3908,4,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,7863903203545732),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0655.rows batchQueries = true := by native_decide
theorem linksP655L3783S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3783S15O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3783S15O0.localLedger at h
  simp at h
theorem linksP655L3880S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S0O0.localLedger at h
  simp at h
theorem linksP655L3880S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP655L3880S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S2O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP655L3880S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S3O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP655L3880S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S4O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP655L3880S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S5O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP655L3880S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S6O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP655L3880S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S7O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP655L3880S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3880S8O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3880S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP655L3890S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3890S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3890S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP655L3908S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3908S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3908S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP655L3908S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3908S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3908S1O0.localLedger at h
  simp at h
theorem linksP655L3908S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3908S2O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3908S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP655L3908S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3908S3O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3908S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP655L3908S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3908S4O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3908S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0655Block0003
