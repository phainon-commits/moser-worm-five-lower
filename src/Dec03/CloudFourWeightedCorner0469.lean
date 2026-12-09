import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0469
def c32599 : Cut := ⟨32599,[(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32599 : AnnotatedLeaf := [⟨⟨49819447708422813,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22238146329505122,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t32599 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c32634 : Cut := ⟨32634,[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]⟩
def f32634 : AnnotatedLeaf := [⟨⟨43741508258123378,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28316085779804557,[0, 7, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t32634 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
def c32902 : Cut := ⟨32902,[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12576616851118056),(-8159090380113836,-6799241983428197),(0,2152720621883097)]⟩
def f32902 : AnnotatedLeaf := [⟨⟨41801554616171862,[4, 12, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30256039421756073,[5, 12, 9, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t32902 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) .done .done)))
def c32945 : Cut := ⟨32945,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-2690900777353873,-2152720621883098),(-20397725950284588,-17678029156913310),(-4305441243766195,-2612933019452952),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f32945 : AnnotatedLeaf := [⟨⟨39108023304290042,[4, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨32949570733637893,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩]
def t32945 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)
def c33171 : Cut := ⟨33171,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33171 : AnnotatedLeaf := [⟨⟨45252699976171615,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26804894061756320,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 8 .terminal)⟩]
def t33171 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c33209 : Cut := ⟨33209,[(70742377520284405,73100456770960552),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33209 : AnnotatedLeaf := [⟨⟨35927682704533403,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36129911333394532,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33209 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c33318 : Cut := ⟨33318,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f33318 : AnnotatedLeaf := [⟨⟨19188654105955640,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨52868939931972295,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33318 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done .done)))
def c33346 : Cut := ⟨33346,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(225491328345906533,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f33346 : AnnotatedLeaf := [⟨⟨45649628007950442,[0, 6, 2, 7, 12, 1, 3, 4, 10]⟩,(.rotate 8 .terminal)⟩,⟨⟨26407966029977493,[10, 0, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t33346 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done))
def cuts : List Cut := [c32599,c32634,c32902,c32945,c33171,c33209,c33318,c33346]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32599,t32599,c32599.box),(f32634,t32634,c32634.box),(f32902,t32902,c32902.box),(f32945,t32945,c32945.box),(f33171,t33171,c33171.box),(f33209,t33209,c33209.box),(f33318,t33318,c33318.box),(f33346,t33346,c33346.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32599 : FifthStrict.CornerKernel.rawCheck f32599 t32599 c32599.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32599 : StrictCut c32599 := physical c32599 f32599 t32599 check32599
theorem check32634 : FifthStrict.CornerKernel.rawCheck f32634 t32634 c32634.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32634 : StrictCut c32634 := physical c32634 f32634 t32634 check32634
theorem check32902 : FifthStrict.CornerKernel.rawCheck f32902 t32902 c32902.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32902 : StrictCut c32902 := physical c32902 f32902 t32902 check32902
theorem check32945 : FifthStrict.CornerKernel.rawCheck f32945 t32945 c32945.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32945 : StrictCut c32945 := physical c32945 f32945 t32945 check32945
theorem check33171 : FifthStrict.CornerKernel.rawCheck f33171 t33171 c33171.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33171 : StrictCut c33171 := physical c33171 f33171 t33171 check33171
theorem check33209 : FifthStrict.CornerKernel.rawCheck f33209 t33209 c33209.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33209 : StrictCut c33209 := physical c33209 f33209 t33209 check33209
theorem check33318 : FifthStrict.CornerKernel.rawCheck f33318 t33318 c33318.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33318 : StrictCut c33318 := physical c33318 f33318 t33318 check33318
theorem check33346 : FifthStrict.CornerKernel.rawCheck f33346 t33346 c33346.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33346 : StrictCut c33346 := physical c33346 f33346 t33346 check33346
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32599
  · exact area32634
  · exact area32902
  · exact area32945
  · exact area33171
  · exact area33209
  · exact area33318
  · exact area33346
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0469
