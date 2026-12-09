import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0805
def c30745 : Cut := ⟨30745,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]⟩
def f30745 : AnnotatedLeaf := [⟨⟨48038396049304488,[4, 0, 5, 1, 6]⟩,.terminal⟩,⟨⟨24019197988623447,[4, 7, 0, 1, 6]⟩,.terminal⟩]
def t30745 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)) .done)
def c30819 : Cut := ⟨30819,[(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30819 : AnnotatedLeaf := [⟨⟨47376049274206506,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24681544763721429,[0, 9, 8, 3, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t30819 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,1) .done .done) .done))))
def c30933 : Cut := ⟨30933,[(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f30933 : AnnotatedLeaf := [⟨⟨55682060332762470,[0, 2, 12, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16375533705165465,[0, 2, 5, 12, 1, 9, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30933 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done)
def c31390 : Cut := ⟨31390,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,1768559438007110),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f31390 : AnnotatedLeaf := [⟨⟨38019873722445542,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨34037720315482393,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩]
def t31390 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)))
def c31518 : Cut := ⟨31518,[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]⟩
def f31518 : AnnotatedLeaf := [⟨⟨39949408845105490,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32108185192822445,[2, 7, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t31518 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done))
def c31519 : Cut := ⟨31519,[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]⟩
def f31519 : AnnotatedLeaf := [⟨⟨39949408845105490,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32108185192822445,[2, 7, 1, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩]
def t31519 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done))
def c31797 : Cut := ⟨31797,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-4305441243766195),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f31797 : AnnotatedLeaf := [⟨⟨40354825333519580,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31702768704408355,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t31797 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)) .done)
def c32001 : Cut := ⟨32001,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,7958517471031995),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f32001 : AnnotatedLeaf := [⟨⟨48277488334469104,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23780105703458831,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t32001 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (2,3) .done .done) .done) .done) .done))
def cuts : List Cut := [c30745,c30819,c30933,c31390,c31518,c31519,c31797,c32001]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30745,t30745,c30745.box),(f30819,t30819,c30819.box),(f30933,t30933,c30933.box),(f31390,t31390,c31390.box),(f31518,t31518,c31518.box),(f31519,t31519,c31519.box),(f31797,t31797,c31797.box),(f32001,t32001,c32001.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30745 : FifthStrict.CornerKernel.rawCheck f30745 t30745 c30745.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30745 : StrictCut c30745 := physical c30745 f30745 t30745 check30745
theorem check30819 : FifthStrict.CornerKernel.rawCheck f30819 t30819 c30819.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30819 : StrictCut c30819 := physical c30819 f30819 t30819 check30819
theorem check30933 : FifthStrict.CornerKernel.rawCheck f30933 t30933 c30933.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30933 : StrictCut c30933 := physical c30933 f30933 t30933 check30933
theorem check31390 : FifthStrict.CornerKernel.rawCheck f31390 t31390 c31390.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31390 : StrictCut c31390 := physical c31390 f31390 t31390 check31390
theorem check31518 : FifthStrict.CornerKernel.rawCheck f31518 t31518 c31518.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31518 : StrictCut c31518 := physical c31518 f31518 t31518 check31518
theorem check31519 : FifthStrict.CornerKernel.rawCheck f31519 t31519 c31519.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31519 : StrictCut c31519 := physical c31519 f31519 t31519 check31519
theorem check31797 : FifthStrict.CornerKernel.rawCheck f31797 t31797 c31797.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31797 : StrictCut c31797 := physical c31797 f31797 t31797 check31797
theorem check32001 : FifthStrict.CornerKernel.rawCheck f32001 t32001 c32001.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32001 : StrictCut c32001 := physical c32001 f32001 t32001 check32001
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30745
  · exact area30819
  · exact area30933
  · exact area31390
  · exact area31518
  · exact area31519
  · exact area31797
  · exact area32001
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0805
