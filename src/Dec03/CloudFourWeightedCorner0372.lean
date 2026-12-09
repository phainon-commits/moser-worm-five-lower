import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0372
def c7256 : Cut := ⟨7256,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f7256 : AnnotatedLeaf := [⟨⟨7531580561897848,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9433780490242121,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2310022635588247,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30714820148332763,[2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22067390201866955,[0, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t7256 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c7288 : Cut := ⟨7288,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7288 : AnnotatedLeaf := [⟨⟨2125419150298211,[5, 12, 0, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨23276439310815934,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21685610334061343,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨375991193051957,[5, 12, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24594134049700488,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t7288 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done .done) .done)
def c7359 : Cut := ⟨7359,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f7359 : AnnotatedLeaf := [⟨⟨8321536443652187,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1099123521070912,[0, 9, 6, 2, 3, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10121976639598297,[2, 7, 3, 4, 12, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5106189832366358,[2, 7, 10, 3, 5, 12, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨47408767601240180,[2, 7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t7359 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c7568 : Cut := ⟨7568,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7568 : AnnotatedLeaf := [⟨⟨6575859803002120,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10937537026940928,[2, 7, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5681820841474435,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12031384851264353,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36830991515246097,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t7568 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
def c7880 : Cut := ⟨7880,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f7880 : AnnotatedLeaf := [⟨⟨5031468994684258,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14359533735417586,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33491668117527425,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1377726931979289,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17797196258319376,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t7880 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c7920 : Cut := ⟨7920,[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7920 : AnnotatedLeaf := [⟨⟨3053835140849818,[0, 2, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13423973038965838,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨23179578769912214,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8231569455482429,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24168637632717634,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7920 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c7921 : Cut := ⟨7921,[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7921 : AnnotatedLeaf := [⟨⟨3053835140849818,[0, 2, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13423973038965838,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨23179578769912214,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8231569455482429,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24168637632717634,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7921 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c7926 : Cut := ⟨7926,[(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7926 : AnnotatedLeaf := [⟨⟨3053835140849818,[0, 2, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13423973038965838,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨23179578769912214,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8231569455482429,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24168637632717634,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7926 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c7256,c7288,c7359,c7568,c7880,c7920,c7921,c7926]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7256,t7256,c7256.box),(f7288,t7288,c7288.box),(f7359,t7359,c7359.box),(f7568,t7568,c7568.box),(f7880,t7880,c7880.box),(f7920,t7920,c7920.box),(f7921,t7921,c7921.box),(f7926,t7926,c7926.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7256 : FifthStrict.CornerKernel.rawCheck f7256 t7256 c7256.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7256 : StrictCut c7256 := physical c7256 f7256 t7256 check7256
theorem check7288 : FifthStrict.CornerKernel.rawCheck f7288 t7288 c7288.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7288 : StrictCut c7288 := physical c7288 f7288 t7288 check7288
theorem check7359 : FifthStrict.CornerKernel.rawCheck f7359 t7359 c7359.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7359 : StrictCut c7359 := physical c7359 f7359 t7359 check7359
theorem check7568 : FifthStrict.CornerKernel.rawCheck f7568 t7568 c7568.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7568 : StrictCut c7568 := physical c7568 f7568 t7568 check7568
theorem check7880 : FifthStrict.CornerKernel.rawCheck f7880 t7880 c7880.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7880 : StrictCut c7880 := physical c7880 f7880 t7880 check7880
theorem check7920 : FifthStrict.CornerKernel.rawCheck f7920 t7920 c7920.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7920 : StrictCut c7920 := physical c7920 f7920 t7920 check7920
theorem check7921 : FifthStrict.CornerKernel.rawCheck f7921 t7921 c7921.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7921 : StrictCut c7921 := physical c7921 f7921 t7921 check7921
theorem check7926 : FifthStrict.CornerKernel.rawCheck f7926 t7926 c7926.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7926 : StrictCut c7926 := physical c7926 f7926 t7926 check7926
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7256
  · exact area7288
  · exact area7359
  · exact area7568
  · exact area7880
  · exact area7920
  · exact area7921
  · exact area7926
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0372
