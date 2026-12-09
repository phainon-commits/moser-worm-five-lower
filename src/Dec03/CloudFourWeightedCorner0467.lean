import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0467
def c31474 : Cut := ⟨31474,[(0,4716158501352293),(226375608064910089,240524083568966969),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(3495681780973992,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f31474 : AnnotatedLeaf := [⟨⟨38900224983697752,[0, 7, 12, 1, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33157369054230183,[0, 2, 3, 1, 5, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t31474 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) .done .done)))
def c31500 : Cut := ⟨31500,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f31500 : AnnotatedLeaf := [⟨⟨47893510277317991,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24164083760609944,[9, 2, 1, 8, 4, 12]⟩,.terminal⟩]
def t31500 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c31563 : Cut := ⟨31563,[(63668139768255964,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31563 : AnnotatedLeaf := [⟨⟨21201872955163565,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨50855721082764370,[2, 7, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31563 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
def c31730 : Cut := ⟨31730,[(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f31730 : AnnotatedLeaf := [⟨⟨30695443747895596,[8, 0, 9, 1, 11, 7]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41362150290032339,[4, 0, 2, 6, 10, 1, 11]⟩,(.rotate 6 .terminal)⟩]
def t31730 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,1) .done .done) .done) .done)
def c31737 : Cut := ⟨31737,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,3812527668870047)]⟩
def f31737 : AnnotatedLeaf := [⟨⟨38095902842836465,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33961691195091470,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t31737 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (0,0) .done .done) .done) .done)
def c31892 : Cut := ⟨31892,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31892 : AnnotatedLeaf := [⟨⟨49680189778645866,[0, 6, 2, 10, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22377404259282069,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t31892 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done))
def c31946 : Cut := ⟨31946,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(0,679924198342819),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f31946 : AnnotatedLeaf := [⟨⟨5932402493835616,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨66125191544092319,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31946 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c32002 : Cut := ⟨32002,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f32002 : AnnotatedLeaf := [⟨⟨23474883858402600,[0, 6, 2, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨48582710179525335,[0, 6, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩]
def t32002 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
def cuts : List Cut := [c31474,c31500,c31563,c31730,c31737,c31892,c31946,c32002]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31474,t31474,c31474.box),(f31500,t31500,c31500.box),(f31563,t31563,c31563.box),(f31730,t31730,c31730.box),(f31737,t31737,c31737.box),(f31892,t31892,c31892.box),(f31946,t31946,c31946.box),(f32002,t32002,c32002.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31474 : FifthStrict.CornerKernel.rawCheck f31474 t31474 c31474.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31474 : StrictCut c31474 := physical c31474 f31474 t31474 check31474
theorem check31500 : FifthStrict.CornerKernel.rawCheck f31500 t31500 c31500.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31500 : StrictCut c31500 := physical c31500 f31500 t31500 check31500
theorem check31563 : FifthStrict.CornerKernel.rawCheck f31563 t31563 c31563.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31563 : StrictCut c31563 := physical c31563 f31563 t31563 check31563
theorem check31730 : FifthStrict.CornerKernel.rawCheck f31730 t31730 c31730.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31730 : StrictCut c31730 := physical c31730 f31730 t31730 check31730
theorem check31737 : FifthStrict.CornerKernel.rawCheck f31737 t31737 c31737.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31737 : StrictCut c31737 := physical c31737 f31737 t31737 check31737
theorem check31892 : FifthStrict.CornerKernel.rawCheck f31892 t31892 c31892.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31892 : StrictCut c31892 := physical c31892 f31892 t31892 check31892
theorem check31946 : FifthStrict.CornerKernel.rawCheck f31946 t31946 c31946.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31946 : StrictCut c31946 := physical c31946 f31946 t31946 check31946
theorem check32002 : FifthStrict.CornerKernel.rawCheck f32002 t32002 c32002.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32002 : StrictCut c32002 := physical c32002 f32002 t32002 check32002
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31474
  · exact area31500
  · exact area31563
  · exact area31730
  · exact area31737
  · exact area31892
  · exact area31946
  · exact area32002
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0467
