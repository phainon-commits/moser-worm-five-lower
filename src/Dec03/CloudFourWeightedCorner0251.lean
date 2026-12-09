import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0251
def c32326 : Cut := ⟨32326,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-2719696793371279),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f32326 : AnnotatedLeaf := [⟨⟨36340759131366507,[9, 0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35716834906561428,[9, 0, 2, 5, 1, 6, 4, 12]⟩,.terminal⟩]
def t32326 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done .done) .done)
def c32412 : Cut := ⟨32412,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32412 : AnnotatedLeaf := [⟨⟨34359496095732145,[0, 9, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37698097942195790,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t32412 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c32536 : Cut := ⟨32536,[(11790396253380733,14148475504056880),(137947636164554584,139716195602561694),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(3767261088295419,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32536 : AnnotatedLeaf := [⟨⟨15642314395221103,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨56415279642706832,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32536 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c32647 : Cut := ⟨32647,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]⟩
def f32647 : AnnotatedLeaf := [⟨⟨39160566116595430,[0, 2, 3, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32897027921332505,[0, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32647 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c32678 : Cut := ⟨32678,[(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,3059658892542687),(2152720621883097,3229080932824645)]⟩
def f32678 : AnnotatedLeaf := [⟨⟨28366920106555306,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨43690673931372629,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32678 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c32714 : Cut := ⟨32714,[(63668139768255964,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f32714 : AnnotatedLeaf := [⟨⟨34565910117885372,[0, 9, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37491683920042563,[0, 7, 2, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32714 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c32729 : Cut := ⟨32729,[(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(10763603109415485,11964953802399284),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]⟩
def f32729 : AnnotatedLeaf := [⟨⟨46727579927029100,[2, 5, 12, 1, 4, 7, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25330014110898835,[11, 0, 12, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t32729 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c32770 : Cut := ⟨32770,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f32770 : AnnotatedLeaf := [⟨⟨31114628785205670,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨40942965252722265,[2, 7, 1, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩]
def t32770 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c32326,c32412,c32536,c32647,c32678,c32714,c32729,c32770]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32326,t32326,c32326.box),(f32412,t32412,c32412.box),(f32536,t32536,c32536.box),(f32647,t32647,c32647.box),(f32678,t32678,c32678.box),(f32714,t32714,c32714.box),(f32729,t32729,c32729.box),(f32770,t32770,c32770.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32326 : FifthStrict.CornerKernel.rawCheck f32326 t32326 c32326.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32326 : StrictCut c32326 := physical c32326 f32326 t32326 check32326
theorem check32412 : FifthStrict.CornerKernel.rawCheck f32412 t32412 c32412.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32412 : StrictCut c32412 := physical c32412 f32412 t32412 check32412
theorem check32536 : FifthStrict.CornerKernel.rawCheck f32536 t32536 c32536.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32536 : StrictCut c32536 := physical c32536 f32536 t32536 check32536
theorem check32647 : FifthStrict.CornerKernel.rawCheck f32647 t32647 c32647.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32647 : StrictCut c32647 := physical c32647 f32647 t32647 check32647
theorem check32678 : FifthStrict.CornerKernel.rawCheck f32678 t32678 c32678.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32678 : StrictCut c32678 := physical c32678 f32678 t32678 check32678
theorem check32714 : FifthStrict.CornerKernel.rawCheck f32714 t32714 c32714.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32714 : StrictCut c32714 := physical c32714 f32714 t32714 check32714
theorem check32729 : FifthStrict.CornerKernel.rawCheck f32729 t32729 c32729.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32729 : StrictCut c32729 := physical c32729 f32729 t32729 check32729
theorem check32770 : FifthStrict.CornerKernel.rawCheck f32770 t32770 c32770.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32770 : StrictCut c32770 := physical c32770 f32770 t32770 check32770
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32326
  · exact area32412
  · exact area32536
  · exact area32647
  · exact area32678
  · exact area32714
  · exact area32729
  · exact area32770
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0251
