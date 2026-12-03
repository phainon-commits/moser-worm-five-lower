import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0610
def c12907 : Cut := ⟨12907,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12907 : AnnotatedLeaf := [⟨⟨15123779502661892,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨787844153584038,[0, 9, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13554728276358824,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21600576896804475,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨17124688102561063,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3865977105957642,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t12907 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
theorem check12907 : FifthStrict.CornerKernel.rawCheck f12907 t12907 c12907.box = true := by decide +kernel
theorem area12907 : StrictCut c12907 := physical c12907 f12907 t12907 check12907
def c12925 : Cut := ⟨12925,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12925 : AnnotatedLeaf := [⟨⟨5260114076603409,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9076964984942949,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5740136331753390,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17858373137860381,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17716880053573971,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16405125453193833,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t12925 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
theorem check12925 : FifthStrict.CornerKernel.rawCheck f12925 t12925 c12925.box = true := by decide +kernel
theorem area12925 : StrictCut c12925 := physical c12925 f12925 t12925 check12925
def c12926 : Cut := ⟨12926,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f12926 : AnnotatedLeaf := [⟨⟨5260114076603409,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9076964984942949,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5740136331753390,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17858373137860381,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17716880053573971,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16405125453193833,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t12926 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
theorem check12926 : FifthStrict.CornerKernel.rawCheck f12926 t12926 c12926.box = true := by decide +kernel
theorem area12926 : StrictCut c12926 := physical c12926 f12926 t12926 check12926
def c12930 : Cut := ⟨12930,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12930 : AnnotatedLeaf := [⟨⟨5260114076603409,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9076964984942949,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5740136331753390,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17858373137860381,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17716880053573971,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16405125453193833,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t12930 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
theorem check12930 : FifthStrict.CornerKernel.rawCheck f12930 t12930 c12930.box = true := by decide +kernel
theorem area12930 : StrictCut c12930 := physical c12930 f12930 t12930 check12930
def c12988 : Cut := ⟨12988,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12988 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12988 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done))
theorem check12988 : FifthStrict.CornerKernel.rawCheck f12988 t12988 c12988.box = true := by decide +kernel
theorem area12988 : StrictCut c12988 := physical c12988 f12988 t12988 check12988
def c12993 : Cut := ⟨12993,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12993 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12993 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)
theorem check12993 : FifthStrict.CornerKernel.rawCheck f12993 t12993 c12993.box = true := by decide +kernel
theorem area12993 : StrictCut c12993 := physical c12993 f12993 t12993 check12993
def c13012 : Cut := ⟨13012,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f13012 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13012 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done))
theorem check13012 : FifthStrict.CornerKernel.rawCheck f13012 t13012 c13012.box = true := by decide +kernel
theorem area13012 : StrictCut c13012 := physical c13012 f13012 t13012 check13012
def c13033 : Cut := ⟨13033,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f13033 : AnnotatedLeaf := [⟨⟨24806092399099817,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1015244085082283,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨972495341001279,[0, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9515700751209287,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨33376196548847315,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2371864912687952,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t13033 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
theorem check13033 : FifthStrict.CornerKernel.rawCheck f13033 t13033 c13033.box = true := by decide +kernel
theorem area13033 : StrictCut c13033 := physical c13033 f13033 t13033 check13033
def cuts : List Cut := [c12907,c12925,c12926,c12930,c12988,c12993,c13012,c13033]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12907
  · exact area12925
  · exact area12926
  · exact area12930
  · exact area12988
  · exact area12993
  · exact area13012
  · exact area13033
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0610
