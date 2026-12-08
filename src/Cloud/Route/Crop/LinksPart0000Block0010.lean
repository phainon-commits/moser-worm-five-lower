import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0010
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,6853,1,0),[(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-403149988851220)]),((0,6853,3,0),[(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-746070637725838)]),((0,6853,5,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-106880146932696)]),((0,6853,9,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12768232405183714,-10763603109415486),(-21757574346970227,-19037877553598949),(-12916323731298583,-11017569379026222),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6853,11,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-14927865512062870,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-442613771377972)]),((0,6853,13,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-11185992475874832),(-13598483966856393,-10878787173485114),(-14458418933817054,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-827340795161515)]),((0,6853,16,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-97621466674763)]),((0,6853,18,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12888469147747282,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10995039131098383),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6853,21,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-88298655158136)]),((0,6853,24,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10969886707323504),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6859,0,0),[(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14375589450046396,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6867,0,0),[(60131020892241743,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8773807589955904),(-20397725950284588,-19037877553598949),(-12916323731298583,-12378143575827809),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((0,6874,0,0),[(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12505123468041445,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6874,1,0),[(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12801826376100137,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L6853S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L6853S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L6853S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L6853S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L6853S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S11O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L6853S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S13O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L6853S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S15O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S15O0.localLedger at h
  simp at h
theorem linksP0L6853S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S16O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L6853S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S17O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S17O0.localLedger at h
  simp at h
theorem linksP0L6853S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S18O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L6853S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S21O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L6853S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6853S24O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6853S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L6859S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6859S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6859S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L6867S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6867S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6867S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L6874S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6874S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6874S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L6874S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6874S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6874S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0010
