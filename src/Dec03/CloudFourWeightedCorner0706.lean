import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0706
def c17792 : Cut := ⟨17792,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17792 : AnnotatedLeaf := [⟨⟨2102443302436704,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22739188167863124,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27798503747733592,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19417458819894513,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17792 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)
def c17891 : Cut := ⟨17891,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,10611356628042660),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f17891 : AnnotatedLeaf := [⟨⟨25142146416414277,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14076129114036654,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18645607684986702,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14193710822490300,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t17891 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)
def c17938 : Cut := ⟨17938,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17938 : AnnotatedLeaf := [⟨⟨6263133670193130,[9, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨19864338545401599,[9, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨4030644929189588,[0, 5, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨41899476893143617,[0, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17938 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done) .done)
def c18052 : Cut := ⟨18052,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12361331097986879,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f18052 : AnnotatedLeaf := [⟨⟨11144445148016473,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15218364117159706,[0, 9, 2, 5, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33830141338206354,[0, 2, 5, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11864643434545400,[0, 9, 2, 5, 10, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18052 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done)))
def c18057 : Cut := ⟨18057,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12911995231624725,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f18057 : AnnotatedLeaf := [⟨⟨12509846830820784,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15072440628689028,[0, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4900908983036063,[0, 9, 2, 5, 3, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39574397595382060,[0, 9, 2, 5, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18057 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done)))
def c18160 : Cut := ⟨18160,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-10198862975142295),(6458161865649291,8610882487532388),(-11218749272656524,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18160 : AnnotatedLeaf := [⟨⟨2339489942461734,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8512842078005888,[4, 7, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨52185793155894513,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨9019468861565800,[0, 2, 8, 5, 3, 10, 1, 6, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t18160 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done)
def c18167 : Cut := ⟨18167,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18167 : AnnotatedLeaf := [⟨⟨3279205852562091,[2, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18502458717189301,[4, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨32654236343405170,[2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17621693124771373,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18167 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done))
def c18280 : Cut := ⟨18280,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f18280 : AnnotatedLeaf := [⟨⟨14385218218107307,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24158785365720335,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15381301973777368,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18132288480322924,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18280 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done))))
def cuts : List Cut := [c17792,c17891,c17938,c18052,c18057,c18160,c18167,c18280]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17792,t17792,c17792.box),(f17891,t17891,c17891.box),(f17938,t17938,c17938.box),(f18052,t18052,c18052.box),(f18057,t18057,c18057.box),(f18160,t18160,c18160.box),(f18167,t18167,c18167.box),(f18280,t18280,c18280.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17792 : FifthStrict.CornerKernel.rawCheck f17792 t17792 c17792.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17792 : StrictCut c17792 := physical c17792 f17792 t17792 check17792
theorem check17891 : FifthStrict.CornerKernel.rawCheck f17891 t17891 c17891.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17891 : StrictCut c17891 := physical c17891 f17891 t17891 check17891
theorem check17938 : FifthStrict.CornerKernel.rawCheck f17938 t17938 c17938.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17938 : StrictCut c17938 := physical c17938 f17938 t17938 check17938
theorem check18052 : FifthStrict.CornerKernel.rawCheck f18052 t18052 c18052.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18052 : StrictCut c18052 := physical c18052 f18052 t18052 check18052
theorem check18057 : FifthStrict.CornerKernel.rawCheck f18057 t18057 c18057.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18057 : StrictCut c18057 := physical c18057 f18057 t18057 check18057
theorem check18160 : FifthStrict.CornerKernel.rawCheck f18160 t18160 c18160.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18160 : StrictCut c18160 := physical c18160 f18160 t18160 check18160
theorem check18167 : FifthStrict.CornerKernel.rawCheck f18167 t18167 c18167.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18167 : StrictCut c18167 := physical c18167 f18167 t18167 check18167
theorem check18280 : FifthStrict.CornerKernel.rawCheck f18280 t18280 c18280.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18280 : StrictCut c18280 := physical c18280 f18280 t18280 check18280
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17792
  · exact area17891
  · exact area17938
  · exact area18052
  · exact area18057
  · exact area18160
  · exact area18167
  · exact area18280
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0706
