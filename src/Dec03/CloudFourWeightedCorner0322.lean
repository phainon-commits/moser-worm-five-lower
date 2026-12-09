import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0322
def c12491 : Cut := ⟨12491,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]⟩
def f12491 : AnnotatedLeaf := [⟨⟨9198493855084311,[0, 9, 5, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19214505253005399,[5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34172862281315031,[0, 9, 5, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9471732648523193,[0, 9, 5, 11, 12]⟩,.terminal⟩]
def t12491 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c12588 : Cut := ⟨12588,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12588 : AnnotatedLeaf := [⟨⟨32606509860685277,[2, 5, 12, 1, 9, 4, 7, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5815167022121323,[0, 12, 1, 9, 4, 7, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18271111038116694,[4, 11, 2, 12, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15364806117004641,[2, 3, 12, 1, 9, 4, 7, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t12588 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c12730 : Cut := ⟨12730,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f12730 : AnnotatedLeaf := [⟨⟨23192521348306179,[2, 7, 10, 1, 3, 5, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨17293409534973679,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7389645627976379,[0, 9, 6, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24182017526671698,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t12730 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c12753 : Cut := ⟨12753,[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f12753 : AnnotatedLeaf := [⟨⟨18616908658490870,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14833021793580673,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26379537147401709,[4, 0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12228126438454681,[4, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t12753 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c12764 : Cut := ⟨12764,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12764 : AnnotatedLeaf := [⟨⟨914444880440136,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨936550348873227,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34934081439969625,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35272517368644947,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t12764 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c12775 : Cut := ⟨12775,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12775 : AnnotatedLeaf := [⟨⟨1164575307233007,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34058092222296014,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5885849324919443,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30949077183479471,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12775 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c12819 : Cut := ⟨12819,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-14518048034035320,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-69788500401673)]⟩
def f12819 : AnnotatedLeaf := [⟨⟨17978570681092791,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11970493518171325,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26232444971885770,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15876084866778048,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t12819 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c12885 : Cut := ⟨12885,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12885 : AnnotatedLeaf := [⟨⟨23912478386010266,[4, 0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23870312948110250,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11175037703968434,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13099764999838983,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t12885 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c12491,c12588,c12730,c12753,c12764,c12775,c12819,c12885]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12491,t12491,c12491.box),(f12588,t12588,c12588.box),(f12730,t12730,c12730.box),(f12753,t12753,c12753.box),(f12764,t12764,c12764.box),(f12775,t12775,c12775.box),(f12819,t12819,c12819.box),(f12885,t12885,c12885.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12491 : FifthStrict.CornerKernel.rawCheck f12491 t12491 c12491.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12491 : StrictCut c12491 := physical c12491 f12491 t12491 check12491
theorem check12588 : FifthStrict.CornerKernel.rawCheck f12588 t12588 c12588.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12588 : StrictCut c12588 := physical c12588 f12588 t12588 check12588
theorem check12730 : FifthStrict.CornerKernel.rawCheck f12730 t12730 c12730.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12730 : StrictCut c12730 := physical c12730 f12730 t12730 check12730
theorem check12753 : FifthStrict.CornerKernel.rawCheck f12753 t12753 c12753.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12753 : StrictCut c12753 := physical c12753 f12753 t12753 check12753
theorem check12764 : FifthStrict.CornerKernel.rawCheck f12764 t12764 c12764.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12764 : StrictCut c12764 := physical c12764 f12764 t12764 check12764
theorem check12775 : FifthStrict.CornerKernel.rawCheck f12775 t12775 c12775.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12775 : StrictCut c12775 := physical c12775 f12775 t12775 check12775
theorem check12819 : FifthStrict.CornerKernel.rawCheck f12819 t12819 c12819.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12819 : StrictCut c12819 := physical c12819 f12819 t12819 check12819
theorem check12885 : FifthStrict.CornerKernel.rawCheck f12885 t12885 c12885.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12885 : StrictCut c12885 := physical c12885 f12885 t12885 check12885
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12491
  · exact area12588
  · exact area12730
  · exact area12753
  · exact area12764
  · exact area12775
  · exact area12819
  · exact area12885
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0322
