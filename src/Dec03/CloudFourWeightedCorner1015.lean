import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1015
def c33763 : Cut := ⟨33763,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33763 : AnnotatedLeaf := [⟨⟨25301713562898032,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46755880475029903,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t33763 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (2,1) (.branch (0,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done) .done)) .done) .done))
def c34843 : Cut := ⟨34843,[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-6436554675501079,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f34843 : AnnotatedLeaf := [⟨⟨18410162739059504,[0, 2, 7, 1, 9, 8, 5, 4, 10]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨53647431298868431,[0, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34843 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))))) .done)
def c5093 : Cut := ⟨5093,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5093 : AnnotatedLeaf := [⟨⟨32281587109131106,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17954514757726387,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21821492171070442,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t5093 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (1,3) .done (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done) .done)) .done) .done)
def c5094 : Cut := ⟨5094,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5094 : AnnotatedLeaf := [⟨⟨43969737212468430,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨23517476309604885,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4570380515854620,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t5094 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done))) .done) .done)
def c5142 : Cut := ⟨5142,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f5142 : AnnotatedLeaf := [⟨⟨20923908552376843,[0, 6, 2, 7, 10, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34095905381516139,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17037780104034953,[0, 9, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5142 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,1) (.branch (2,1) (.branch (0,1) (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done) .done) .done) .done))
def c5714 : Cut := ⟨5714,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5714 : AnnotatedLeaf := [⟨⟨20325235109962506,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13852411253308753,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨37879947674656675,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t5714 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) .done .done)))))) .done) .done)
def c8327 : Cut := ⟨8327,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8327 : AnnotatedLeaf := [⟨⟨36521080882545818,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23375979766553961,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12160533388828155,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t8327 : CornerProof.Search := (.branch (1,0) (.branch (0,1) (.branch (2,0) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (2,3) (.branch (0,3) .done .done) .done))))) .done) .done)
def c9693 : Cut := ⟨9693,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f9693 : AnnotatedLeaf := [⟨⟨37674145853822394,[2, 1, 11, 12, 4, 6]⟩,.terminal⟩,⟨⟨14087626191395782,[2, 7, 10, 1, 12, 4, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20295821992709758,[4, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t9693 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,3) (.branch (2,0) (.branch (0,0) .done .done) .done) (.branch (1,1) .done .done))) .done)) .done)
def cuts : List Cut := [c33763,c34843,c5093,c5094,c5142,c5714,c8327,c9693]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33763,t33763,c33763.box),(f34843,t34843,c34843.box),(f5093,t5093,c5093.box),(f5094,t5094,c5094.box),(f5142,t5142,c5142.box),(f5714,t5714,c5714.box),(f8327,t8327,c8327.box),(f9693,t9693,c9693.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33763 : FifthStrict.CornerKernel.rawCheck f33763 t33763 c33763.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33763 : StrictCut c33763 := physical c33763 f33763 t33763 check33763
theorem check34843 : FifthStrict.CornerKernel.rawCheck f34843 t34843 c34843.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34843 : StrictCut c34843 := physical c34843 f34843 t34843 check34843
theorem check5093 : FifthStrict.CornerKernel.rawCheck f5093 t5093 c5093.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5093 : StrictCut c5093 := physical c5093 f5093 t5093 check5093
theorem check5094 : FifthStrict.CornerKernel.rawCheck f5094 t5094 c5094.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5094 : StrictCut c5094 := physical c5094 f5094 t5094 check5094
theorem check5142 : FifthStrict.CornerKernel.rawCheck f5142 t5142 c5142.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5142 : StrictCut c5142 := physical c5142 f5142 t5142 check5142
theorem check5714 : FifthStrict.CornerKernel.rawCheck f5714 t5714 c5714.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5714 : StrictCut c5714 := physical c5714 f5714 t5714 check5714
theorem check8327 : FifthStrict.CornerKernel.rawCheck f8327 t8327 c8327.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8327 : StrictCut c8327 := physical c8327 f8327 t8327 check8327
theorem check9693 : FifthStrict.CornerKernel.rawCheck f9693 t9693 c9693.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9693 : StrictCut c9693 := physical c9693 f9693 t9693 check9693
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33763
  · exact area34843
  · exact area5093
  · exact area5094
  · exact area5142
  · exact area5714
  · exact area8327
  · exact area9693
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1015
