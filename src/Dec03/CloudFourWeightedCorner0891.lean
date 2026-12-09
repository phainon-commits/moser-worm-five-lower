import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0891
def c17525 : Cut := ⟨17525,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17525 : AnnotatedLeaf := [⟨⟨725293695901424,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3904396493486782,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26883135953628095,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21327571324394809,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨16289029084215120,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2928167486301703,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17525 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (0,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)) .done)
def c17527 : Cut := ⟨17527,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17527 : AnnotatedLeaf := [⟨⟨725293695901424,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3904396493486782,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26883135953628095,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21327571324394809,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨16289029084215120,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2928167486301703,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17527 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (0,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)) .done)
def c18050 : Cut := ⟨18050,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18050 : AnnotatedLeaf := [⟨⟨13399788335230731,[5, 6, 12, 1, 4, 0]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27232120897908336,[10, 0, 2, 1, 7]⟩,.terminal⟩,⟨⟨9274390912378246,[5, 6, 12, 1, 4, 8]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2288512223387362,[5, 6, 12, 1, 7, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16552483177496285,[11, 5, 6, 12, 1, 9, 7, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3310298491526973,[5, 6, 12, 1, 9, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t18050 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done))
def c18051 : Cut := ⟨18051,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10952722588423670,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f18051 : AnnotatedLeaf := [⟨⟨7023193627996759,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5322690255037542,[0, 8, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨727703228335461,[2, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12883127577475715,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨1371922762087478,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨44728956586994977,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t18051 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done)))) .done)
def c18254 : Cut := ⟨18254,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f18254 : AnnotatedLeaf := [⟨⟨21683993455394336,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8158119187861391,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17084944681636538,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1860809760000710,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨17339494185413418,[5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5930232767621540,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18254 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) .done .done)))))
def c18282 : Cut := ⟨18282,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f18282 : AnnotatedLeaf := [⟨⟨12402946232041227,[2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16144997394601725,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8187954634672795,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12974698957322994,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12091588394622290,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10255408424666902,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18282 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (1,3) .done .done)))))
def c18285 : Cut := ⟨18285,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-8159090380113836,-2719696793371279),(-6458161865649292,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f18285 : AnnotatedLeaf := [⟨⟨16000105337604441,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨1812553652152084,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28904234893475044,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1329686707787541,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9145695598660856,[0, 9, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14865317848247967,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18285 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) .done (.branch (2,3) .done .done)))))
def c18286 : Cut := ⟨18286,[(58951981266903670,61310060517579817),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f18286 : AnnotatedLeaf := [⟨⟨7580000526854343,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3860114644227767,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15872511947162759,[2, 7, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19115906253108516,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨243737910066096,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25385322756508452,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18286 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done))))
def cuts : List Cut := [c17525,c17527,c18050,c18051,c18254,c18282,c18285,c18286]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17525,t17525,c17525.box),(f17527,t17527,c17527.box),(f18050,t18050,c18050.box),(f18051,t18051,c18051.box),(f18254,t18254,c18254.box),(f18282,t18282,c18282.box),(f18285,t18285,c18285.box),(f18286,t18286,c18286.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17525 : FifthStrict.CornerKernel.rawCheck f17525 t17525 c17525.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17525 : StrictCut c17525 := physical c17525 f17525 t17525 check17525
theorem check17527 : FifthStrict.CornerKernel.rawCheck f17527 t17527 c17527.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17527 : StrictCut c17527 := physical c17527 f17527 t17527 check17527
theorem check18050 : FifthStrict.CornerKernel.rawCheck f18050 t18050 c18050.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18050 : StrictCut c18050 := physical c18050 f18050 t18050 check18050
theorem check18051 : FifthStrict.CornerKernel.rawCheck f18051 t18051 c18051.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18051 : StrictCut c18051 := physical c18051 f18051 t18051 check18051
theorem check18254 : FifthStrict.CornerKernel.rawCheck f18254 t18254 c18254.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18254 : StrictCut c18254 := physical c18254 f18254 t18254 check18254
theorem check18282 : FifthStrict.CornerKernel.rawCheck f18282 t18282 c18282.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18282 : StrictCut c18282 := physical c18282 f18282 t18282 check18282
theorem check18285 : FifthStrict.CornerKernel.rawCheck f18285 t18285 c18285.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18285 : StrictCut c18285 := physical c18285 f18285 t18285 check18285
theorem check18286 : FifthStrict.CornerKernel.rawCheck f18286 t18286 c18286.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18286 : StrictCut c18286 := physical c18286 f18286 t18286 check18286
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17525
  · exact area17527
  · exact area18050
  · exact area18051
  · exact area18254
  · exact area18282
  · exact area18285
  · exact area18286
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0891
