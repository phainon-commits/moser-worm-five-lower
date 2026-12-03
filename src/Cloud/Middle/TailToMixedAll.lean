import Cloud.Middle.SnapshotCoverage
import Cloud.Middle.TailToMixedGroup00
import Cloud.Middle.TailToMixedGroup01
import Cloud.Middle.TailToMixedGroup02
import Cloud.Middle.TailToMixedGroup03
import Cloud.Middle.TailToMixedGroup04
import Cloud.Middle.TailToMixedGroup05
import Cloud.Middle.TailToMixedGroup06
import Cloud.Middle.TailToMixedGroup07
import Cloud.Middle.TailToMixedGroup08
import Cloud.Middle.TailToMixedGroup09
import Cloud.Middle.TailToMixedGroup10
import Cloud.Middle.TailToMixedGroup11
import Cloud.Middle.TailToMixedGroup12
import Cloud.Middle.TailToMixedGroup13
import Cloud.Middle.TailToMixedGroup14
import Cloud.Middle.TailToMixedGroup15
import Cloud.Middle.TailToMixedGroup16
import Cloud.Middle.TailToMixedGroup17
import Cloud.Middle.TailToMixedGroup18
import Cloud.Middle.TailToMixedGroup19
import Cloud.Middle.TailToMixedGroup20
import Cloud.Middle.TailToMixedGroup21
import Cloud.Middle.TailToMixedGroup22
import Cloud.Middle.TailToMixedGroup23
import Cloud.Middle.TailToMixedGroup24
import Cloud.Middle.TailToMixedGroup25
import Cloud.Middle.TailToMixedGroup26
import Cloud.Middle.TailToMixedGroup27
import Cloud.Middle.TailToMixedGroup28
import Cloud.Middle.TailToMixedGroup29
import Cloud.Middle.TailToMixedGroup30
import Cloud.Middle.TailToMixedGroup31
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.TailToMixedAll
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem shard_size : tailAdaptiveView.shardRows.size = 1024 := by native_decide
theorem forward (n : Nat) (hi : n < 1024)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : tailAdaptiveView.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  by_cases h0 : n < 32
  · exact FifthStrict.CloudMiddle.TailToMixedGroup00.forward n (by omega) h0 id b p w eq lookup inside
  by_cases h1 : n < 64
  · exact FifthStrict.CloudMiddle.TailToMixedGroup01.forward n (by omega) h1 id b p w eq lookup inside
  by_cases h2 : n < 96
  · exact FifthStrict.CloudMiddle.TailToMixedGroup02.forward n (by omega) h2 id b p w eq lookup inside
  by_cases h3 : n < 128
  · exact FifthStrict.CloudMiddle.TailToMixedGroup03.forward n (by omega) h3 id b p w eq lookup inside
  by_cases h4 : n < 160
  · exact FifthStrict.CloudMiddle.TailToMixedGroup04.forward n (by omega) h4 id b p w eq lookup inside
  by_cases h5 : n < 192
  · exact FifthStrict.CloudMiddle.TailToMixedGroup05.forward n (by omega) h5 id b p w eq lookup inside
  by_cases h6 : n < 224
  · exact FifthStrict.CloudMiddle.TailToMixedGroup06.forward n (by omega) h6 id b p w eq lookup inside
  by_cases h7 : n < 256
  · exact FifthStrict.CloudMiddle.TailToMixedGroup07.forward n (by omega) h7 id b p w eq lookup inside
  by_cases h8 : n < 288
  · exact FifthStrict.CloudMiddle.TailToMixedGroup08.forward n (by omega) h8 id b p w eq lookup inside
  by_cases h9 : n < 320
  · exact FifthStrict.CloudMiddle.TailToMixedGroup09.forward n (by omega) h9 id b p w eq lookup inside
  by_cases h10 : n < 352
  · exact FifthStrict.CloudMiddle.TailToMixedGroup10.forward n (by omega) h10 id b p w eq lookup inside
  by_cases h11 : n < 384
  · exact FifthStrict.CloudMiddle.TailToMixedGroup11.forward n (by omega) h11 id b p w eq lookup inside
  by_cases h12 : n < 416
  · exact FifthStrict.CloudMiddle.TailToMixedGroup12.forward n (by omega) h12 id b p w eq lookup inside
  by_cases h13 : n < 448
  · exact FifthStrict.CloudMiddle.TailToMixedGroup13.forward n (by omega) h13 id b p w eq lookup inside
  by_cases h14 : n < 480
  · exact FifthStrict.CloudMiddle.TailToMixedGroup14.forward n (by omega) h14 id b p w eq lookup inside
  by_cases h15 : n < 512
  · exact FifthStrict.CloudMiddle.TailToMixedGroup15.forward n (by omega) h15 id b p w eq lookup inside
  by_cases h16 : n < 544
  · exact FifthStrict.CloudMiddle.TailToMixedGroup16.forward n (by omega) h16 id b p w eq lookup inside
  by_cases h17 : n < 576
  · exact FifthStrict.CloudMiddle.TailToMixedGroup17.forward n (by omega) h17 id b p w eq lookup inside
  by_cases h18 : n < 608
  · exact FifthStrict.CloudMiddle.TailToMixedGroup18.forward n (by omega) h18 id b p w eq lookup inside
  by_cases h19 : n < 640
  · exact FifthStrict.CloudMiddle.TailToMixedGroup19.forward n (by omega) h19 id b p w eq lookup inside
  by_cases h20 : n < 672
  · exact FifthStrict.CloudMiddle.TailToMixedGroup20.forward n (by omega) h20 id b p w eq lookup inside
  by_cases h21 : n < 704
  · exact FifthStrict.CloudMiddle.TailToMixedGroup21.forward n (by omega) h21 id b p w eq lookup inside
  by_cases h22 : n < 736
  · exact FifthStrict.CloudMiddle.TailToMixedGroup22.forward n (by omega) h22 id b p w eq lookup inside
  by_cases h23 : n < 768
  · exact FifthStrict.CloudMiddle.TailToMixedGroup23.forward n (by omega) h23 id b p w eq lookup inside
  by_cases h24 : n < 800
  · exact FifthStrict.CloudMiddle.TailToMixedGroup24.forward n (by omega) h24 id b p w eq lookup inside
  by_cases h25 : n < 832
  · exact FifthStrict.CloudMiddle.TailToMixedGroup25.forward n (by omega) h25 id b p w eq lookup inside
  by_cases h26 : n < 864
  · exact FifthStrict.CloudMiddle.TailToMixedGroup26.forward n (by omega) h26 id b p w eq lookup inside
  by_cases h27 : n < 896
  · exact FifthStrict.CloudMiddle.TailToMixedGroup27.forward n (by omega) h27 id b p w eq lookup inside
  by_cases h28 : n < 928
  · exact FifthStrict.CloudMiddle.TailToMixedGroup28.forward n (by omega) h28 id b p w eq lookup inside
  by_cases h29 : n < 960
  · exact FifthStrict.CloudMiddle.TailToMixedGroup29.forward n (by omega) h29 id b p w eq lookup inside
  by_cases h30 : n < 992
  · exact FifthStrict.CloudMiddle.TailToMixedGroup30.forward n (by omega) h30 id b p w eq lookup inside
  exact FifthStrict.CloudMiddle.TailToMixedGroup31.forward n (by omega) hi id b p w eq lookup inside
theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : tailAdaptiveView.has (nativeCoord p)) : U4 < normArea5 p w ∨ mixedView.has (nativeCoord p) := by
  obtain ⟨k,b,lookup,hit⟩ := inside
  have hi := part_lt lookup
  rw [shard_size] at hi
  exact forward k.1 hi k b p w rfl lookup hit
#print axioms carries
end FifthStrict.CloudMiddle.TailToMixedAll
