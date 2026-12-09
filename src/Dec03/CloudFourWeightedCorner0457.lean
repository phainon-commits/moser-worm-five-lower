import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0457
def c19102 : Cut := ⟨19102,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19102 : AnnotatedLeaf := [⟨⟨38353920334499202,[4, 7, 12, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨33703673703428733,[4, 7, 12, 0, 9, 2, 3, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩]
def t19102 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c19146 : Cut := ⟨19146,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19146 : AnnotatedLeaf := [⟨⟨43803979309850500,[4, 0, 9, 8, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28253614728077435,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t19146 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (0,1) .done .done) .done) .done)
def c19796 : Cut := ⟨19796,[(70742377520284405,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9956332876209325,-9687242798473938),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f19796 : AnnotatedLeaf := [⟨⟨34060058890210091,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨37997535147717844,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19796 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done .done)))
def c19903 : Cut := ⟨19903,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f19903 : AnnotatedLeaf := [⟨⟨4981435871290147,[0, 6, 2, 7, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨67076158166637788,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t19903 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def c20093 : Cut := ⟨20093,[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12721288323819885,-10763603109415486),(-17678029156913310,-16318180760227671),(-16764099092868222,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-621782817225459)]⟩
def f20093 : AnnotatedLeaf := [⟨⟨17074169837542453,[8, 5, 1, 12, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨54983424200385482,[4, 7, 8, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t20093 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c20129 : Cut := ⟨20129,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20129 : AnnotatedLeaf := [⟨⟨36286859186335008,[7, 0, 9, 2, 5, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨35770734851592927,[9, 2, 10, 1, 4, 7, 0]⟩,(.rotate 4 .terminal)⟩]
def t20129 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c20145 : Cut := ⟨20145,[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f20145 : AnnotatedLeaf := [⟨⟨607222067140620,[4, 12, 0, 2, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨71450371970787315,[4, 12, 9, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t20145 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c20514 : Cut := ⟨20514,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20514 : AnnotatedLeaf := [⟨⟨41175973066703912,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30881620971224023,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t20514 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) .done .done)))
def cuts : List Cut := [c19102,c19146,c19796,c19903,c20093,c20129,c20145,c20514]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19102,t19102,c19102.box),(f19146,t19146,c19146.box),(f19796,t19796,c19796.box),(f19903,t19903,c19903.box),(f20093,t20093,c20093.box),(f20129,t20129,c20129.box),(f20145,t20145,c20145.box),(f20514,t20514,c20514.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19102 : FifthStrict.CornerKernel.rawCheck f19102 t19102 c19102.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19102 : StrictCut c19102 := physical c19102 f19102 t19102 check19102
theorem check19146 : FifthStrict.CornerKernel.rawCheck f19146 t19146 c19146.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19146 : StrictCut c19146 := physical c19146 f19146 t19146 check19146
theorem check19796 : FifthStrict.CornerKernel.rawCheck f19796 t19796 c19796.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19796 : StrictCut c19796 := physical c19796 f19796 t19796 check19796
theorem check19903 : FifthStrict.CornerKernel.rawCheck f19903 t19903 c19903.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19903 : StrictCut c19903 := physical c19903 f19903 t19903 check19903
theorem check20093 : FifthStrict.CornerKernel.rawCheck f20093 t20093 c20093.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20093 : StrictCut c20093 := physical c20093 f20093 t20093 check20093
theorem check20129 : FifthStrict.CornerKernel.rawCheck f20129 t20129 c20129.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20129 : StrictCut c20129 := physical c20129 f20129 t20129 check20129
theorem check20145 : FifthStrict.CornerKernel.rawCheck f20145 t20145 c20145.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20145 : StrictCut c20145 := physical c20145 f20145 t20145 check20145
theorem check20514 : FifthStrict.CornerKernel.rawCheck f20514 t20514 c20514.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20514 : StrictCut c20514 := physical c20514 f20514 t20514 check20514
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19102
  · exact area19146
  · exact area19796
  · exact area19903
  · exact area20093
  · exact area20129
  · exact area20145
  · exact area20514
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0457
