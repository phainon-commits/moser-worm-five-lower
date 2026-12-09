import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0404
def c31920 : Cut := ⟨31920,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,10611356628042660),(0,679924198342819),(-7717209074179259,-4305441243766195),(-4079545190056918,-3399620991714099),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31920 : AnnotatedLeaf := [⟨⟨15713040164461468,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21933475674919162,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6869790950518339,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19852940691338064,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7688346556690900,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31920 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c31992 : Cut := ⟨31992,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f31992 : AnnotatedLeaf := [⟨⟨15649066351546711,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨169905465843064,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15998024346286756,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24381858479478644,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15858739394772759,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31992 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c32005 : Cut := ⟨32005,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]⟩
def f32005 : AnnotatedLeaf := [⟨⟨17968207988468395,[0, 9, 2, 7, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17667984490780422,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨6060290377731434,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨18236842517825640,[2, 7, 10, 11, 1, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12124268663122043,[0, 9, 2, 7, 11, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32005 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c32006 : Cut := ⟨32006,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292)]⟩
def f32006 : AnnotatedLeaf := [⟨⟨17968207988468395,[0, 9, 2, 7, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17667984490780422,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨6060290377731434,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨18236842517825640,[2, 7, 10, 11, 1, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12124268663122043,[0, 9, 2, 7, 11, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩]
def t32006 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c32121 : Cut := ⟨32121,[(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f32121 : AnnotatedLeaf := [⟨⟨7253058015772347,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨249445520525430,[4, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17507866715338880,[4, 5, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30210080542028011,[4, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16837143244263266,[0, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32121 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c32248 : Cut := ⟨32248,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f32248 : AnnotatedLeaf := [⟨⟨16674556147176238,[0, 9, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨404887729789039,[0, 8, 5, 10, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨29049350053687599,[0, 2, 10, 3, 7, 12]⟩,.terminal⟩,⟨⟨14240071021169640,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11688729086105418,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t32248 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def c32520 : Cut := ⟨32520,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8539484941055848),(0,5439393586742556),(0,4305441243766194)]⟩
def f32520 : AnnotatedLeaf := [⟨⟨3790374069776617,[0, 8, 5, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6559917643341898,[0, 8, 5, 3, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29143453193361726,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13559782999579908,[0, 8, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal (.cut 2 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19004066131867785,[0, 8, 2, 5, 3, 10, 1, 6, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩]
def t32520 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c32666 : Cut := ⟨32666,[(4716158501352293,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(3814252727671314,8610882487532388),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32666 : AnnotatedLeaf := [⟨⟨22108069762187705,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7078594972080825,[0, 9, 8, 5, 10, 1, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23159468674036169,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1384562241914406,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18326898387708828,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 4 6 true (.side 1 true) .terminal (.cut 0 2 true (.side 4 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal)))⟩]
def t32666 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c31920,c31992,c32005,c32006,c32121,c32248,c32520,c32666]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31920,t31920,c31920.box),(f31992,t31992,c31992.box),(f32005,t32005,c32005.box),(f32006,t32006,c32006.box),(f32121,t32121,c32121.box),(f32248,t32248,c32248.box),(f32520,t32520,c32520.box),(f32666,t32666,c32666.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31920 : FifthStrict.CornerKernel.rawCheck f31920 t31920 c31920.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31920 : StrictCut c31920 := physical c31920 f31920 t31920 check31920
theorem check31992 : FifthStrict.CornerKernel.rawCheck f31992 t31992 c31992.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31992 : StrictCut c31992 := physical c31992 f31992 t31992 check31992
theorem check32005 : FifthStrict.CornerKernel.rawCheck f32005 t32005 c32005.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32005 : StrictCut c32005 := physical c32005 f32005 t32005 check32005
theorem check32006 : FifthStrict.CornerKernel.rawCheck f32006 t32006 c32006.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32006 : StrictCut c32006 := physical c32006 f32006 t32006 check32006
theorem check32121 : FifthStrict.CornerKernel.rawCheck f32121 t32121 c32121.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32121 : StrictCut c32121 := physical c32121 f32121 t32121 check32121
theorem check32248 : FifthStrict.CornerKernel.rawCheck f32248 t32248 c32248.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32248 : StrictCut c32248 := physical c32248 f32248 t32248 check32248
theorem check32520 : FifthStrict.CornerKernel.rawCheck f32520 t32520 c32520.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32520 : StrictCut c32520 := physical c32520 f32520 t32520 check32520
theorem check32666 : FifthStrict.CornerKernel.rawCheck f32666 t32666 c32666.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32666 : StrictCut c32666 := physical c32666 f32666 t32666 check32666
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31920
  · exact area31992
  · exact area32005
  · exact area32006
  · exact area32121
  · exact area32248
  · exact area32520
  · exact area32666
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0404
