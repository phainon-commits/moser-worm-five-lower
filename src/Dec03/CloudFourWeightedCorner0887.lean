import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0887
def c11735 : Cut := ⟨11735,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8474983306328738,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f11735 : AnnotatedLeaf := [⟨⟨6248852064964461,[4, 0, 2, 1, 9, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨5972347693148136,[0, 2, 7, 1, 9, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8102399644465247,[2, 12, 1, 8, 10, 11, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨35424306943443701,[2, 1, 4, 11, 0, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3606404543223950,[2, 7, 12, 1, 8, 4, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12703283148682439,[0, 2, 7, 12, 1, 9, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11735 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (2,0) .done .done) .done) (.branch (1,1) .done (.branch (2,1) .done .done)))
def c11903 : Cut := ⟨11903,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11903 : AnnotatedLeaf := [⟨⟨7278657917231802,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨592490901438373,[9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12426814529859571,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27093390213408234,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13477108511611351,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11189131964378602,[2, 1, 4, 12, 0]⟩,.terminal⟩]
def t11903 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)) .done)
def c11909 : Cut := ⟨11909,[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11909 : AnnotatedLeaf := [⟨⟨15897587373139711,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5000892507545191,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11120659451748371,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18371203089831845,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6274599546625505,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15392652069037310,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11909 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))) .done)
def c12506 : Cut := ⟨12506,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f12506 : AnnotatedLeaf := [⟨⟨12291778310267081,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨6080490295208867,[0, 9, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28089187036734632,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6025330495148050,[0, 9, 6, 2, 7, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3248542179013357,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16322265721555945,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t12506 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done .done)) .done) .done))
def c12601 : Cut := ⟨12601,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-63011483682406),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def f12601 : AnnotatedLeaf := [⟨⟨10062771165975380,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3811807669390419,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8229471121880906,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22279144002036159,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9557878232243209,[0, 7, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18116521846401861,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12601 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done))
def c12992 : Cut := ⟨12992,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f12992 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12992 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done) .done)
def c12994 : Cut := ⟨12994,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f12994 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12994 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done) .done)
def c13001 : Cut := ⟨13001,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13001 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13001 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done) .done)
def cuts : List Cut := [c11735,c11903,c11909,c12506,c12601,c12992,c12994,c13001]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11735,t11735,c11735.box),(f11903,t11903,c11903.box),(f11909,t11909,c11909.box),(f12506,t12506,c12506.box),(f12601,t12601,c12601.box),(f12992,t12992,c12992.box),(f12994,t12994,c12994.box),(f13001,t13001,c13001.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11735 : FifthStrict.CornerKernel.rawCheck f11735 t11735 c11735.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11735 : StrictCut c11735 := physical c11735 f11735 t11735 check11735
theorem check11903 : FifthStrict.CornerKernel.rawCheck f11903 t11903 c11903.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11903 : StrictCut c11903 := physical c11903 f11903 t11903 check11903
theorem check11909 : FifthStrict.CornerKernel.rawCheck f11909 t11909 c11909.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11909 : StrictCut c11909 := physical c11909 f11909 t11909 check11909
theorem check12506 : FifthStrict.CornerKernel.rawCheck f12506 t12506 c12506.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12506 : StrictCut c12506 := physical c12506 f12506 t12506 check12506
theorem check12601 : FifthStrict.CornerKernel.rawCheck f12601 t12601 c12601.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12601 : StrictCut c12601 := physical c12601 f12601 t12601 check12601
theorem check12992 : FifthStrict.CornerKernel.rawCheck f12992 t12992 c12992.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12992 : StrictCut c12992 := physical c12992 f12992 t12992 check12992
theorem check12994 : FifthStrict.CornerKernel.rawCheck f12994 t12994 c12994.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12994 : StrictCut c12994 := physical c12994 f12994 t12994 check12994
theorem check13001 : FifthStrict.CornerKernel.rawCheck f13001 t13001 c13001.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13001 : StrictCut c13001 := physical c13001 f13001 t13001 check13001
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11735
  · exact area11903
  · exact area11909
  · exact area12506
  · exact area12601
  · exact area12992
  · exact area12994
  · exact area13001
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0887
