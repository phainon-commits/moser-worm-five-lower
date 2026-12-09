import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0770
def c17439 : Cut := ⟨17439,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-114838187618245),(-5439393586742557,0),(0,2152720621883097)]⟩
def f17439 : AnnotatedLeaf := [⟨⟨16720995016027272,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25461222893730146,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9839407602597956,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6247794829696942,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3891240570459670,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9896933125415947,[0, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t17439 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done)
def c17504 : Cut := ⟨17504,[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-12516442274912923,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17504 : AnnotatedLeaf := [⟨⟨724338859997533,[0, 9, 6, 7, 3, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨778422479836235,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨7787252154060667,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13716569357892362,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨27109408445354287,[0, 9, 6, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21941602740786848,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17504 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,0) .done .done))) .done)
def c17546 : Cut := ⟨17546,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7955946691866020)]⟩
def f17546 : AnnotatedLeaf := [⟨⟨11630832034275042,[0, 2, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4225313127138424,[0, 6, 2, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10535413714689560,[0, 6, 2, 7, 12, 1, 9, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7081383240682123,[0, 6, 2, 7, 1, 9, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21330104271612859,[0, 2, 12, 1, 5, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17254547649529926,[0, 6, 2, 12, 1, 3, 4, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t17546 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done)
def c17628 : Cut := ⟨17628,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f17628 : AnnotatedLeaf := [⟨⟨10338916546858209,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2896823654946136,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30357087587315310,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3559650982138757,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13253984752269184,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11651130514400338,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t17628 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done))
def c17705 : Cut := ⟨17705,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f17705 : AnnotatedLeaf := [⟨⟨1470474853961165,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1275799302107092,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39239534682419942,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16314667880460726,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5837016037555127,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7920101281423881,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t17705 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done))
def c17776 : Cut := ⟨17776,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f17776 : AnnotatedLeaf := [⟨⟨1621409356563988,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨781293902901052,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17852322317573828,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨30921803456193710,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3921801785249465,[6, 2, 7, 10, 1, 3, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨16958963219445891,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17776 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (0,0) (.branch (0,1) .done .done) .done) .done))
def c18058 : Cut := ⟨18058,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12911972173194633,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18058 : AnnotatedLeaf := [⟨⟨2565664246570388,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1860787638319340,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36135477206073209,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21018314953320822,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1708791295010774,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8768558698633400,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18058 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done)))
def c18072 : Cut := ⟨18072,[(60720540704910780,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18072 : AnnotatedLeaf := [⟨⟨2565664246570388,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1860787638319340,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36135477206073209,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21018314953320822,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1708791295010774,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8768558698633400,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18072 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))))
def cuts : List Cut := [c17439,c17504,c17546,c17628,c17705,c17776,c18058,c18072]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17439,t17439,c17439.box),(f17504,t17504,c17504.box),(f17546,t17546,c17546.box),(f17628,t17628,c17628.box),(f17705,t17705,c17705.box),(f17776,t17776,c17776.box),(f18058,t18058,c18058.box),(f18072,t18072,c18072.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17439 : FifthStrict.CornerKernel.rawCheck f17439 t17439 c17439.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17439 : StrictCut c17439 := physical c17439 f17439 t17439 check17439
theorem check17504 : FifthStrict.CornerKernel.rawCheck f17504 t17504 c17504.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17504 : StrictCut c17504 := physical c17504 f17504 t17504 check17504
theorem check17546 : FifthStrict.CornerKernel.rawCheck f17546 t17546 c17546.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17546 : StrictCut c17546 := physical c17546 f17546 t17546 check17546
theorem check17628 : FifthStrict.CornerKernel.rawCheck f17628 t17628 c17628.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17628 : StrictCut c17628 := physical c17628 f17628 t17628 check17628
theorem check17705 : FifthStrict.CornerKernel.rawCheck f17705 t17705 c17705.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17705 : StrictCut c17705 := physical c17705 f17705 t17705 check17705
theorem check17776 : FifthStrict.CornerKernel.rawCheck f17776 t17776 c17776.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17776 : StrictCut c17776 := physical c17776 f17776 t17776 check17776
theorem check18058 : FifthStrict.CornerKernel.rawCheck f18058 t18058 c18058.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18058 : StrictCut c18058 := physical c18058 f18058 t18058 check18058
theorem check18072 : FifthStrict.CornerKernel.rawCheck f18072 t18072 c18072.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18072 : StrictCut c18072 := physical c18072 f18072 t18072 check18072
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17439
  · exact area17504
  · exact area17546
  · exact area17628
  · exact area17705
  · exact area17776
  · exact area18058
  · exact area18072
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0770
