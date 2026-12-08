import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0000
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,405,0,0),[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-2476909899187557,0),(-5439393586742557,0),(441277103008568,4305441243766194)]),((643,405,1,0),[(16506554754733027,18864634005409174),(254672559073023850,268821034577080730),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4195675910768219,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((643,606,8,0),[(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-4305441243766195,-505125895933695),(-5439393586742557,0),(0,4305441243766194)]),((643,2016,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-6923728863032106,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2016,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-7279312192907009,-4305441243766195),(-8159090380113836,-5439393586742557),(0,1994662289360903)]),((643,2016,2,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-6458161865649292,-5919981710178518),(-16318180760227671,-13598483966856393),(-7600717885353783,-4663345548745059),(-8159090380113836,-5439393586742557),(0,1477744888738840)]),((643,2016,3,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-5747754692940645,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((643,2016,4,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-6139149926476458,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2139020311528666)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L405S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L405S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L405S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L405S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L405S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L405S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L606S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S0O0.localLedger at h
  simp at h
theorem linksP643L606S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S1O0.localLedger at h
  simp at h
theorem linksP643L606S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S2O0.localLedger at h
  simp at h
theorem linksP643L606S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S3O0.localLedger at h
  simp at h
theorem linksP643L606S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S4O0.localLedger at h
  simp at h
theorem linksP643L606S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S5O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S5O0.localLedger at h
  simp at h
theorem linksP643L606S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S6O0.localLedger at h
  simp at h
theorem linksP643L606S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S7O0.localLedger at h
  simp at h
theorem linksP643L606S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L606S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L606S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L2016S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L2016S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L2016S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L2016S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L2016S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2016S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2016S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0000
