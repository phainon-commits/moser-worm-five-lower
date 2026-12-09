import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0815
def c16928 : Cut := ⟨16928,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16928 : AnnotatedLeaf := [⟨⟨57368685919213643,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8742174954691600,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5946733164022691,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t16928 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))))
def c17166 : Cut := ⟨17166,[(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f17166 : AnnotatedLeaf := [⟨⟨29823197020417614,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35922857655979030,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6311539361531291,[0, 2, 1, 4, 7]⟩,.terminal⟩]
def t17166 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) .done (.branch (1,2) (.branch (0,0) .done .done) .done)) .done))
def c17234 : Cut := ⟨17234,[(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f17234 : AnnotatedLeaf := [⟨⟨26093754495661872,[0, 9, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10552219923519808,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨35411619618746255,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t17234 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done))
def c17241 : Cut := ⟨17241,[(4716158501352293,9432317002704587),(129104838974519034,130873398412526144),(0,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f17241 : AnnotatedLeaf := [⟨⟨2352192399253928,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42357719050077811,[0, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27347682588596196,[0, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t17241 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)) .done)
def c17567 : Cut := ⟨17567,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f17567 : AnnotatedLeaf := [⟨⟨41002496900018294,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨28470062366324942,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨2585034771584698,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t17567 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done) .done)
def c17571 : Cut := ⟨17571,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17571 : AnnotatedLeaf := [⟨⟨31589811219994499,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨877852087718192,[0, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39589930730215243,[0, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t17571 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) (.branch (1,1) .done .done) .done))))
def c17837 : Cut := ⟨17837,[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12874200302975891),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f17837 : AnnotatedLeaf := [⟨⟨11026471302136073,[0, 9, 6, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨28857883442668817,[2, 6, 10, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32173239293123044,[0, 9, 6, 10, 1, 11, 7, 8]⟩,.terminal⟩]
def t17837 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done))
def c17981 : Cut := ⟨17981,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17981 : AnnotatedLeaf := [⟨⟨18978900502549131,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24330578884472476,[0, 9, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28748114650906328,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17981 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,0) .done .done)))) .done)
def cuts : List Cut := [c16928,c17166,c17234,c17241,c17567,c17571,c17837,c17981]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16928,t16928,c16928.box),(f17166,t17166,c17166.box),(f17234,t17234,c17234.box),(f17241,t17241,c17241.box),(f17567,t17567,c17567.box),(f17571,t17571,c17571.box),(f17837,t17837,c17837.box),(f17981,t17981,c17981.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16928 : FifthStrict.CornerKernel.rawCheck f16928 t16928 c16928.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16928 : StrictCut c16928 := physical c16928 f16928 t16928 check16928
theorem check17166 : FifthStrict.CornerKernel.rawCheck f17166 t17166 c17166.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17166 : StrictCut c17166 := physical c17166 f17166 t17166 check17166
theorem check17234 : FifthStrict.CornerKernel.rawCheck f17234 t17234 c17234.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17234 : StrictCut c17234 := physical c17234 f17234 t17234 check17234
theorem check17241 : FifthStrict.CornerKernel.rawCheck f17241 t17241 c17241.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17241 : StrictCut c17241 := physical c17241 f17241 t17241 check17241
theorem check17567 : FifthStrict.CornerKernel.rawCheck f17567 t17567 c17567.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17567 : StrictCut c17567 := physical c17567 f17567 t17567 check17567
theorem check17571 : FifthStrict.CornerKernel.rawCheck f17571 t17571 c17571.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17571 : StrictCut c17571 := physical c17571 f17571 t17571 check17571
theorem check17837 : FifthStrict.CornerKernel.rawCheck f17837 t17837 c17837.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17837 : StrictCut c17837 := physical c17837 f17837 t17837 check17837
theorem check17981 : FifthStrict.CornerKernel.rawCheck f17981 t17981 c17981.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17981 : StrictCut c17981 := physical c17981 f17981 t17981 check17981
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16928
  · exact area17166
  · exact area17234
  · exact area17241
  · exact area17567
  · exact area17571
  · exact area17837
  · exact area17981
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0815
