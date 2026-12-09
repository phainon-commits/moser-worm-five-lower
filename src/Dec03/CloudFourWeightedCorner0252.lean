import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0252
def c32796 : Cut := ⟨32796,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-2239011752471336),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f32796 : AnnotatedLeaf := [⟨⟨31705170960478392,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨40352423077449543,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32796 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c32944 : Cut := ⟨32944,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-8159090380113836),(-4305441243766195,-1296378806849136),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f32944 : AnnotatedLeaf := [⟨⟨43006115258797268,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29051478779130667,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩]
def t32944 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c32970 : Cut := ⟨32970,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,3211552923074920),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f32970 : AnnotatedLeaf := [⟨⟨40346585835871719,[4, 0, 2, 10, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31711008202056216,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32970 : CornerProof.Search := (.branch (1,1) (.branch (0,0) .done .done) .done)
def c33208 : Cut := ⟨33208,[(69563337894946331,70742377520284405),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11518082868365550),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f33208 : AnnotatedLeaf := [⟨⟨19588089453776611,[0, 2, 8, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨52469504584151324,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33208 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c33339 : Cut := ⟨33339,[(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(2152720621883097,3229080932824645)]⟩
def f33339 : AnnotatedLeaf := [⟨⟨36840358786298246,[0, 2, 1, 9, 3, 5, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨35217235251629689,[0, 6, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33339 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def c33546 : Cut := ⟨33546,[(0,2358079250676146),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(11176172466959343,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f33546 : AnnotatedLeaf := [⟨⟨32141466577895930,[8, 0, 2, 6, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨39916127460032005,[2, 6, 10, 1, 8, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t33546 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c33623 : Cut := ⟨33623,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]⟩
def f33623 : AnnotatedLeaf := [⟨⟨15676799214172616,[0, 9, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨56380794823755319,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33623 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c33636 : Cut := ⟨33636,[(7074237752028440,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10225422953944710,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,14530864197710904),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f33636 : AnnotatedLeaf := [⟨⟨40403338757223961,[8, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨31654255280703974,[8, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t33636 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c32796,c32944,c32970,c33208,c33339,c33546,c33623,c33636]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32796,t32796,c32796.box),(f32944,t32944,c32944.box),(f32970,t32970,c32970.box),(f33208,t33208,c33208.box),(f33339,t33339,c33339.box),(f33546,t33546,c33546.box),(f33623,t33623,c33623.box),(f33636,t33636,c33636.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32796 : FifthStrict.CornerKernel.rawCheck f32796 t32796 c32796.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32796 : StrictCut c32796 := physical c32796 f32796 t32796 check32796
theorem check32944 : FifthStrict.CornerKernel.rawCheck f32944 t32944 c32944.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32944 : StrictCut c32944 := physical c32944 f32944 t32944 check32944
theorem check32970 : FifthStrict.CornerKernel.rawCheck f32970 t32970 c32970.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32970 : StrictCut c32970 := physical c32970 f32970 t32970 check32970
theorem check33208 : FifthStrict.CornerKernel.rawCheck f33208 t33208 c33208.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33208 : StrictCut c33208 := physical c33208 f33208 t33208 check33208
theorem check33339 : FifthStrict.CornerKernel.rawCheck f33339 t33339 c33339.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33339 : StrictCut c33339 := physical c33339 f33339 t33339 check33339
theorem check33546 : FifthStrict.CornerKernel.rawCheck f33546 t33546 c33546.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33546 : StrictCut c33546 := physical c33546 f33546 t33546 check33546
theorem check33623 : FifthStrict.CornerKernel.rawCheck f33623 t33623 c33623.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33623 : StrictCut c33623 := physical c33623 f33623 t33623 check33623
theorem check33636 : FifthStrict.CornerKernel.rawCheck f33636 t33636 c33636.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33636 : StrictCut c33636 := physical c33636 f33636 t33636 check33636
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32796
  · exact area32944
  · exact area32970
  · exact area33208
  · exact area33339
  · exact area33546
  · exact area33623
  · exact area33636
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0252
