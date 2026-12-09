import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1018
def c6953 : Cut := ⟨6953,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6953 : AnnotatedLeaf := [⟨⟨14633826789428542,[2, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨31706266452080550,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨2243748386357826,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨23473752410061016,[0, 6, 7, 1, 3, 5, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6953 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) (.branch (0,0) .done (.branch (0,2) (.branch (1,3) .done .done) .done))) .done)
def c12553 : Cut := ⟨12553,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-10878787173485114,-2724540865130478),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f12553 : AnnotatedLeaf := [⟨⟨27767304439041329,[0, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37010150473030419,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1786470822535541,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨5493668303320646,[0, 2, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t12553 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done))) .done)
def c12908 : Cut := ⟨12908,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12908 : AnnotatedLeaf := [⟨⟨28281105060490875,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18373762196912899,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9370356270094845,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16032370510429315,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t12908 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,3) .done (.branch (2,1) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)) .done))) .done)
def c17053 : Cut := ⟨17053,[(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f17053 : AnnotatedLeaf := [⟨⟨37373507304092540,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6663102237946848,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9011877377861122,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19009107118027424,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17053 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done)))))
def c17480 : Cut := ⟨17480,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17480 : AnnotatedLeaf := [⟨⟨24616885370304084,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9073134682401134,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28664579982855835,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9702994002366881,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t17480 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)))) .done) .done)
def c17493 : Cut := ⟨17493,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17493 : AnnotatedLeaf := [⟨⟨40863764558193527,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7481272270596429,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1626289674919278,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22086267534218699,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17493 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,3) (.branch (0,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,0) (.branch (1,1) .done .done) .done) .done)) .done) .done) .done))
def c17729 : Cut := ⟨17729,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-2719696793371279,-679924198342820),(-2152720621883098,0)]⟩
def f17729 : AnnotatedLeaf := [⟨⟨32647054867410568,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8367768235698951,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24230915377640272,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6811855557178144,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17729 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done))) .done)) .done)
def c17982 : Cut := ⟨17982,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f17982 : AnnotatedLeaf := [⟨⟨13114477660446531,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25804440543215458,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20816731548973441,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12321944285292503,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t17982 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done .done)) .done))) .done)) .done)
def cuts : List Cut := [c6953,c12553,c12908,c17053,c17480,c17493,c17729,c17982]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6953,t6953,c6953.box),(f12553,t12553,c12553.box),(f12908,t12908,c12908.box),(f17053,t17053,c17053.box),(f17480,t17480,c17480.box),(f17493,t17493,c17493.box),(f17729,t17729,c17729.box),(f17982,t17982,c17982.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6953 : FifthStrict.CornerKernel.rawCheck f6953 t6953 c6953.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6953 : StrictCut c6953 := physical c6953 f6953 t6953 check6953
theorem check12553 : FifthStrict.CornerKernel.rawCheck f12553 t12553 c12553.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12553 : StrictCut c12553 := physical c12553 f12553 t12553 check12553
theorem check12908 : FifthStrict.CornerKernel.rawCheck f12908 t12908 c12908.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12908 : StrictCut c12908 := physical c12908 f12908 t12908 check12908
theorem check17053 : FifthStrict.CornerKernel.rawCheck f17053 t17053 c17053.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17053 : StrictCut c17053 := physical c17053 f17053 t17053 check17053
theorem check17480 : FifthStrict.CornerKernel.rawCheck f17480 t17480 c17480.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17480 : StrictCut c17480 := physical c17480 f17480 t17480 check17480
theorem check17493 : FifthStrict.CornerKernel.rawCheck f17493 t17493 c17493.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17493 : StrictCut c17493 := physical c17493 f17493 t17493 check17493
theorem check17729 : FifthStrict.CornerKernel.rawCheck f17729 t17729 c17729.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17729 : StrictCut c17729 := physical c17729 f17729 t17729 check17729
theorem check17982 : FifthStrict.CornerKernel.rawCheck f17982 t17982 c17982.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17982 : StrictCut c17982 := physical c17982 f17982 t17982 check17982
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6953
  · exact area12553
  · exact area12908
  · exact area17053
  · exact area17480
  · exact area17493
  · exact area17729
  · exact area17982
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1018
