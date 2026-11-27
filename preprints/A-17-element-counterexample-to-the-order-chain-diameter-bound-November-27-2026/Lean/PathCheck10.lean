import DataRow10
namespace StanleyGraph
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
private theorem pc10_0 : (List.range' 0 64).all (pathOk row10)=true := by rfl
private theorem pc10_64 : (List.range' 64 64).all (pathOk row10)=true := by rfl
private theorem pc10_128 : (List.range' 128 64).all (pathOk row10)=true := by rfl
private theorem pc10_192 : (List.range' 192 64).all (pathOk row10)=true := by rfl
private theorem pc10_256 : (List.range' 256 64).all (pathOk row10)=true := by rfl
private theorem pc10_320 : (List.range' 320 64).all (pathOk row10)=true := by rfl
private theorem pc10_384 : (List.range' 384 64).all (pathOk row10)=true := by rfl
private theorem pc10_448 : (List.range' 448 64).all (pathOk row10)=true := by rfl
private theorem pc10_512 : (List.range' 512 64).all (pathOk row10)=true := by rfl
private theorem pc10_576 : (List.range' 576 64).all (pathOk row10)=true := by rfl
private theorem pc10_640 : (List.range' 640 64).all (pathOk row10)=true := by rfl
private theorem pc10_704 : (List.range' 704 64).all (pathOk row10)=true := by rfl
private theorem pc10_768 : (List.range' 768 64).all (pathOk row10)=true := by rfl
private theorem pc10_832 : (List.range' 832 64).all (pathOk row10)=true := by rfl
private theorem pc10_896 : (List.range' 896 64).all (pathOk row10)=true := by rfl
private theorem pc10_960 : (List.range' 960 12).all (pathOk row10)=true := by rfl
theorem checkedPath10 : ∀ i<972, (pathOk row10) i=true := by
  intro i hi
  by_cases h0 : i<64
  · exact chunk_sound pc10_0 (by omega) (by omega)
  by_cases h64 : i<128
  · exact chunk_sound pc10_64 (by omega) (by omega)
  by_cases h128 : i<192
  · exact chunk_sound pc10_128 (by omega) (by omega)
  by_cases h192 : i<256
  · exact chunk_sound pc10_192 (by omega) (by omega)
  by_cases h256 : i<320
  · exact chunk_sound pc10_256 (by omega) (by omega)
  by_cases h320 : i<384
  · exact chunk_sound pc10_320 (by omega) (by omega)
  by_cases h384 : i<448
  · exact chunk_sound pc10_384 (by omega) (by omega)
  by_cases h448 : i<512
  · exact chunk_sound pc10_448 (by omega) (by omega)
  by_cases h512 : i<576
  · exact chunk_sound pc10_512 (by omega) (by omega)
  by_cases h576 : i<640
  · exact chunk_sound pc10_576 (by omega) (by omega)
  by_cases h640 : i<704
  · exact chunk_sound pc10_640 (by omega) (by omega)
  by_cases h704 : i<768
  · exact chunk_sound pc10_704 (by omega) (by omega)
  by_cases h768 : i<832
  · exact chunk_sound pc10_768 (by omega) (by omega)
  by_cases h832 : i<896
  · exact chunk_sound pc10_832 (by omega) (by omega)
  by_cases h896 : i<960
  · exact chunk_sound pc10_896 (by omega) (by omega)
  exact chunk_sound pc10_960 (by omega) (by omega)

theorem checkedBalls10 : ∀ b≤5, getB row10 b=ball row10 b := by
  intro b hb
  interval_cases b <;> rfl

end StanleyGraph
