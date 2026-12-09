import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0594
def c29721 : Cut := ⟨29721,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29721 : AnnotatedLeaf := [⟨⟨18061002605056139,[0, 6, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7409837671625443,[0, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26306469279588900,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14539566074400141,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5740718407257310,[0, 9, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t29721 : CornerProof.Search := (.branch (0,1) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
def c29731 : Cut := ⟨29731,[(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,4079545190056917),(-2152720621883098,0)]⟩
def f29731 : AnnotatedLeaf := [⟨⟨16379794758931304,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13574354760916851,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22214642727597019,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5836806349956477,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14051995440526283,[0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29731 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)
def c29747 : Cut := ⟨29747,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29747 : AnnotatedLeaf := [⟨⟨9834231787515213,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5423622413193069,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18534160888031851,[0, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15168357083646107,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23097221865541693,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t29747 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)
def c29782 : Cut := ⟨29782,[(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f29782 : AnnotatedLeaf := [⟨⟨1096657278954027,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36168485673148965,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12483307611584205,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10142004337427203,[0, 6, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12167139136813533,[0, 6, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t29782 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c29793 : Cut := ⟨29793,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,4079545190056917),(-3229080932824647,-1076360310941549)]⟩
def f29793 : AnnotatedLeaf := [⟨⟨17684950973367795,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2440803352024625,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8244589093340439,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26318969713193881,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17368280906001194,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29793 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def c29853 : Cut := ⟨29853,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f29853 : AnnotatedLeaf := [⟨⟨22582046241082716,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14042010924123606,[7, 10, 1, 11, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨612436226702799,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16690840731083245,[7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18130259914935568,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29853 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c29979 : Cut := ⟨29979,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f29979 : AnnotatedLeaf := [⟨⟨15111278894314378,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13403111473952784,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨11474741666703617,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25880974689478552,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨6187487313478604,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t29979 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c30039 : Cut := ⟨30039,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f30039 : AnnotatedLeaf := [⟨⟨6666576141221993,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12435645115960155,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7426331597679300,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6645651984986741,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨38883389198079744,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t30039 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c29721,c29731,c29747,c29782,c29793,c29853,c29979,c30039]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29721,t29721,c29721.box),(f29731,t29731,c29731.box),(f29747,t29747,c29747.box),(f29782,t29782,c29782.box),(f29793,t29793,c29793.box),(f29853,t29853,c29853.box),(f29979,t29979,c29979.box),(f30039,t30039,c30039.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29721 : FifthStrict.CornerKernel.rawCheck f29721 t29721 c29721.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29721 : StrictCut c29721 := physical c29721 f29721 t29721 check29721
theorem check29731 : FifthStrict.CornerKernel.rawCheck f29731 t29731 c29731.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29731 : StrictCut c29731 := physical c29731 f29731 t29731 check29731
theorem check29747 : FifthStrict.CornerKernel.rawCheck f29747 t29747 c29747.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29747 : StrictCut c29747 := physical c29747 f29747 t29747 check29747
theorem check29782 : FifthStrict.CornerKernel.rawCheck f29782 t29782 c29782.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29782 : StrictCut c29782 := physical c29782 f29782 t29782 check29782
theorem check29793 : FifthStrict.CornerKernel.rawCheck f29793 t29793 c29793.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29793 : StrictCut c29793 := physical c29793 f29793 t29793 check29793
theorem check29853 : FifthStrict.CornerKernel.rawCheck f29853 t29853 c29853.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29853 : StrictCut c29853 := physical c29853 f29853 t29853 check29853
theorem check29979 : FifthStrict.CornerKernel.rawCheck f29979 t29979 c29979.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29979 : StrictCut c29979 := physical c29979 f29979 t29979 check29979
theorem check30039 : FifthStrict.CornerKernel.rawCheck f30039 t30039 c30039.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30039 : StrictCut c30039 := physical c30039 f30039 t30039 check30039
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29721
  · exact area29731
  · exact area29747
  · exact area29782
  · exact area29793
  · exact area29853
  · exact area29979
  · exact area30039
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0594
